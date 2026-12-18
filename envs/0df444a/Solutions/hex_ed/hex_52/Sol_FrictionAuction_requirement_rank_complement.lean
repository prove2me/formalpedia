-- Prove2me | solution 1 for FrictionAuction.requirement_rank_complement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:21:30.522854+00:00
-- url     : https://prove2.me/submissions/2e249dc5-b2bc-46c8-bd7e-bebb2a293749

import Theorems.hex_df.hex_80.Thm_DiscreteConvex_MConvexFunctions_mnat_convex_iff_exchange_axiom
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset DiscreteConvex.MConvexFunctions
open DiscreteConvex.EconomicEquilibrium

private noncomputable def costNeg (x : WithBot ℝ) : WithTop ℝ :=
  x.recBotCoe ⊤ (fun r => ((-r : ℝ) : WithTop ℝ))
private lemma costNeg_add (x y : WithBot ℝ) : costNeg (x+y) = costNeg x + costNeg y := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp [costNeg, -WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithBot.coe_add, ← WithTop.coe_add,add_comm]
private lemma costNeg_anti {x y : WithBot ℝ} (h : x ≤ y) : costNeg y ≤ costNeg x := by
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;> simp_all [costNeg,-WithTop.LinearOrderedAddCommGroup.coe_neg]
private lemma costNeg_max (x y : WithBot ℝ) : costNeg (max x y) = min (costNeg x) (costNeg y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (costNeg_anti h)]
  · rw [max_eq_left h,min_eq_left (costNeg_anti h)]
private lemma costNeg_sup {α : Type} (S : Finset α) (f : α → WithBot ℝ) :
    costNeg (S.sup f) = S.inf (fun j => costNeg (f j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => simp [sup_insert,inf_insert,costNeg_max,ih]

private def pad {M : Type} [Fintype M] (x : M → ℤ) : Option M → ℤ :=
  fun j => j.elim (-(∑ k, x k)) x

private lemma liftExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (x y : M → ℤ) (hx : x ∈ FrictionAuction.box mk.s) (hy : y ∈ FrictionAuction.box mk.s)
    (j : Option M) (hj : pad y j < pad x j) :
    ∃ k : Option M, pad x k < pad y k ∧
      let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
      let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
      x' ∈ FrictionAuction.box mk.s ∧ y' ∈ FrictionAuction.box mk.s ∧
        mk.v i x + mk.v i y ≤ mk.v i x' + mk.v i y' ∧
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  classical
  let U := fun z => if z ∈ FrictionAuction.box mk.s then ((mk.v i z : ℝ) : WithBot ℝ) else ⊥
  let f := fun z => costNeg (U z)
  have hu : MNaturalConcave U := mk.v_mnat i
  have dom : DomZ f = UDom U := by
    ext z
    by_cases h : z ∈ FrictionAuction.box mk.s <;> simp [DomZ,UDom,f,U,h,costNeg]
  have hm : MNaturalConvex f := by
    apply (mnat_convex_iff_exchange_axiom f (dom ▸ hu.1)).mpr
    intro x hx y hy j hj
    rw [dom] at hx hy
    have H := costNeg_anti (hu.2 x hx y hy j hj)
    simp only [costNeg_max,costNeg_sup,costNeg_add] at H
    exact H
  have val (z) (hz : z ∈ FrictionAuction.box mk.s) :
      LiftedFunction f (pad z) = ((-mk.v i z : ℝ) : WithTop ℝ) := by
    simp [LiftedFunction,pad,f,U,hz,costNeg,Option.elim]
  obtain ⟨k,hk,H⟩ := hm (pad x) (by simp [DomZ,val x hx]) (pad y) (by simp [DomZ,val y hy])
    j (by simpa [SuppPos] using hj)
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  let X := fun w => pad x w - CharVec j w + CharVec k w
  let Y := fun w => pad y w + CharVec j w - CharVec k w
  change LiftedFunction f X + LiftedFunction f Y ≤ _ at H
  rw [val x hx,val y hy,← WithTop.coe_add] at H
  have finX : LiftedFunction f X ≠ ⊤ := fun eq => by simp [eq] at H
  have finY : LiftedFunction f Y ≠ ⊤ := fun eq => by simp [eq] at H
  have unpack (Z : Option M → ℤ) (hz : LiftedFunction f Z ≠ ⊤) :
      (fun w => Z (some w)) ∈ FrictionAuction.box mk.s ∧ pad (fun w => Z (some w)) = Z := by
    unfold LiftedFunction at hz
    split at hz
    · rename_i eq
      constructor
      · by_contra h
        simp [f,U,h,costNeg] at hz
      · ext w
        cases w <;> simp [pad,Option.elim,eq]
    · contradiction
  obtain ⟨hX,hpX⟩ := unpack X finX
  obtain ⟨hY,hpY⟩ := unpack Y finY
  refine ⟨hX,hY,?_,hpX,hpY⟩
  rw [← hpX,← hpY,val _ hX,val _ hY,← WithTop.coe_add,WithTop.coe_le_coe] at H
  change -(mk.v i _) + -(mk.v i _) ≤ -(mk.v i x) + -(mk.v i y) at H
  change mk.v i x + mk.v i y ≤ mk.v i (fun w => X (some w)) + mk.v i (fun w => Y (some w))
  linarith

private lemma sumChar {M : Type} [Fintype M] [DecidableEq M] (q : M → ℝ) (j : Option M) :
    (∑ w, q w * (CharVec j (some w) : ℝ)) = j.elim 0 q := by
  cases j with
  | none => simp [CharVec,Option.elim]
  | some u => simp [CharVec,Option.elim,ite_mul,mul_ite]

private lemma demandExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p r : M → ℝ) (hp : 0 ≤ p) (hle : p ≤ r) (x y : M → ℤ)
    (hx : x ∈ demand mk i p) (hy : y ∈ demand mk i r)
    (j : Option M) (hj : pad y j < pad x j) (heq : j.elim 0 p = j.elim 0 r) :
    ∃ k : Option M, pad x k < pad y k ∧ ∃ x' ∈ demand mk i p, ∃ y' ∈ demand mk i r,
        pad x' = (fun w => pad x w - CharVec j w + CharVec k w) ∧
        pad y' = (fun w => pad y w + CharVec j w - CharVec k w) := by
  obtain ⟨k,hk,hx',hy',hv,hX,hY⟩ := liftExchange mk i x y hx.1 hy.1 j hj
  let x' := fun w => x w - CharVec j (some w) + CharVec k (some w)
  let y' := fun w => y w + CharVec j (some w) - CharVec k (some w)
  have he (v : Option M) : v.elim 0 (fun w => mk.q i w (p w)) ≤ v.elim 0 (fun w => mk.q i w (r w)) := by
    cases v with
    | none => exact le_rfl
    | some k => exact (mk.q_strictMono i k).monotoneOn (hp k) ((hp k).trans (hle k)) (hle k)
  have hjq : j.elim 0 (fun w => mk.q i w (p w)) = j.elim 0 (fun w => mk.q i w (r w)) := by
    cases j with
    | none => rfl
    | some j => exact congrArg (mk.q i j) heq
  have H : utility mk i x p + utility mk i y r ≤ utility mk i x' p + utility mk i y' r := by
    unfold utility
    dsimp only [x',y']
    simp only [Int.cast_add,Int.cast_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sumChar]
    linarith [he k]
  have h1 := hx.2 x' hx'
  have h2 := hy.2 y' hy'
  refine ⟨k,hk,x',⟨hx',fun z hz => (hx.2 z hz).trans (by linarith)⟩,
    y',⟨hy',fun z hz => (hy.2 z hz).trans (by linarith)⟩,hX,hY⟩

private def extreme {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (lo : Bool)
    (mk : Market N M) (i : N) (p : M → ℝ) (x : M → ℤ) : Prop :=
  x ∈ demand mk i p ∧ ∀ y ∈ demand mk i p,
    if lo then setSum x univ ≤ setSum y univ else setSum y univ ≤ setSum x univ

private lemma minExtreme {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (hp : 0 ≤ p) (x : M → ℤ) : x ∈ minDemand mk i p ↔ extreme true mk i p x := by
  constructor
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    change setSum x univ ≤ setSum y univ
    by_contra! h
    have hlt : pad x none < pad y none := neg_lt_neg h
    obtain ⟨k,hk,y',hy',x',hx',_,H⟩ := demandExchange mk i p p hp le_rfl y x hy hx.1 none hlt rfl
    cases k with
    | none => exact hk.not_gt hlt
    | some k =>
      have he w := congrFun H (some w)
      simp [pad,CharVec,Option.elim] at he
      have eq := hx.2 x' hx' (fun w => by by_cases hw : w = k <;> simp [he,hw])
      have hh := he k
      simp [eq] at hh <;> omega
  · rintro ⟨hx,H⟩
    refine ⟨hx,fun y hy hyx => ?_⟩
    by_contra hn
    obtain ⟨k,hk⟩ : ∃ k, y k < x k := by
      by_contra! h; exact hn (le_antisymm hyx h)
    have h := sum_lt_sum (s := univ) (fun j _ => hyx j) ⟨k,mem_univ _,hk⟩
    exact h.not_ge (H y hy)

open FrictionAuction Finset
private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩
private lemma minBelow {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (x) (hx : x ∈ demand mk i p) : ∃ y ∈ minDemand mk i p, y ≤ x := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hm z : z ∈ F ↔ z ∈ demand mk i p := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1
  obtain ⟨y,hyx,hy⟩ := F.finite_toSet.isPWO.exists_le_minimal ((hm _).2 hx)
  exact ⟨y,⟨(hm _).1 hy.1,fun z hz h => le_antisymm h (hy.2 ((hm _).2 hz) h)⟩,hyx⟩

private lemma minSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ minDemand mk i p, rankMin mk i S p = setSum x S) ∧
      ∀ x ∈ minDemand mk i p, setSum x S ≤ rankMin mk i S p := by
  classical
  let G := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have hm z : z ∈ G ↔ z ∈ minDemand mk i p := by
    simp only [G,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := minBelow mk p i x hx
  have hn : G.Nonempty := ⟨y,(hm _).2 hy⟩
  have he : rankMin mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  exact ⟨⟨z,(hm _).1 hz,hit⟩,fun v hv => G.le_sup' _ ((hm _).2 hv)⟩

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) (S : Finset M) :
    req mk i S p = rankMin mk i univ p - rankMin mk i (univ \ S) p := by
  obtain ⟨b,hb,ht⟩ := (minSpec mk p i univ).1
  have total (x) (hx : x ∈ minDemand mk i p) : setSum x univ = rankMin mk i univ p := by
    rw [ht]
    exact le_antisymm (((minExtreme mk i p hp x).mp hx).2 b hb.1)
      (((minExtreme mk i p hp b).mp hb).2 x hx.1)
  have part (x : M → ℤ) : setSum x (univ \ S) + setSum x S = setSum x univ := sum_sdiff (subset_univ _)
  obtain ⟨x,hx,hit⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,hyx⟩ := minBelow mk p i x hx
  obtain ⟨z,hz,hr⟩ := (minSpec mk p i (univ \ S)).1
  have hle : setSum y S ≤ setSum x S := sum_le_sum (fun j _ => hyx j)
  linarith [part y,part z,total y hy,total z hz,(minSpec mk p i (univ \ S)).2 y hy,
    (req_spec mk p i S).2 z hz.1]
