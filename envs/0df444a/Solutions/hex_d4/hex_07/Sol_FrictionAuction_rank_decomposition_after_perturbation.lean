-- Prove2me | solution 1 for FrictionAuction.rank_decomposition_after_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:42.534272+00:00
-- url     : https://prove2.me/submissions/dcb588db-29d4-4c87-8c1d-db22fa1c63de

import Theorems.hex_5e.hex_41.Thm_FrictionAuction_lemma_3_7
import Theorems.hex_0a.hex_fc.Thm_FrictionAuction_active_requirement_after_perturbation
import Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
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

private def deficit {M : Type} [Fintype M] (x y : M → ℤ) : ℤ := ∑ w, max (pad x w - pad y w) 0

private lemma deficit_step {M : Type} [Fintype M] [DecidableEq M] (x y x' y' : M → ℤ)
    (j k : Option M) (hj : pad y j < pad x j) (hk : pad x k < pad y k)
    (hx : pad x' = fun w => pad x w - CharVec j w + CharVec k w)
    (hy : pad y' = fun w => pad y w + CharVec j w - CharVec k w) :
    deficit x' y < deficit x y ∧ deficit x y' < deficit x y := by
  have hne : j ≠ k := fun eq => (eq ▸ hj).not_gt hk
  have he (w : Option M) : max (pad x' w - pad y w) 0 = max (pad x w - pad y w) 0 - CharVec j w ∧
      max (pad x w - pad y' w) 0 = max (pad x w - pad y w) 0 - CharVec j w := by
    rw [hx,hy]
    by_cases hw : w = j
    · subst w; simp [CharVec,hne]; omega
    · by_cases hw' : w = k
      · subst w; simp [CharVec,hw]; omega
      · simp [CharVec,hw,hw']
  have hsum : ∑ w, CharVec j w = 1 := by simp [CharVec]
  unfold deficit
  simp_rw [fun w => (he w).1,fun w => (he w).2,sum_sub_distrib,hsum]
  omega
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

private def optInd {M : Type} [DecidableEq M] (X : Finset M) (k : Option M) : ℤ :=
  k.elim 0 (fun j => if j ∈ X then 1 else 0)
private lemma char_sum {M : Type} [DecidableEq M] (X : Finset M) (k : Option M) :
    (∑ w ∈ X, CharVec k (some w)) = optInd X k := by
  cases k <;> simp [optInd,CharVec,Option.elim]

private lemma mixDemand {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) (S : Finset M) (n : ℤ)
    (hfix : ∀ z ∈ demand mk i p, setSum z S = n)
    (x y : M → ℤ) (hx : x ∈ demand mk i p) (hy : y ∈ demand mk i p) :
    ∃ z ∈ demand mk i p, (∀ j ∈ S, z j = x j) ∧ ∀ j ∉ S, z j = y j := by
  classical
  let F := (boxFin mk.s).filter (fun z => z ∈ demand mk i p ∧ ∀ j ∉ S, z j = y j)
  have hm z : z ∈ F ↔ z ∈ demand mk i p ∧ ∀ j ∉ S, z j = y j := by
    simp only [F,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨z,hz,H⟩ := F.exists_min_image (deficit x) ⟨y,(hm _).2 ⟨hy,fun _ _ => rfl⟩⟩
  obtain ⟨hz',hout⟩ := (hm _).1 hz
  have ge (j) (hj : j ∈ S) : x j ≤ z j := by
    by_contra! h
    have hpz : pad z (some j) < pad x (some j) := h
    obtain ⟨k,hk,x',hx',z',hnew,hX,hZ⟩ := demandExchange mk i p p hp le_rfl x z hx hz' (some j) hpz rfl
    have hc w : z' w = z w + CharVec (some j) (some w) - CharVec k (some w) := congrFun hZ (some w)
    have sumZ : setSum z' S = setSum z S + 1 - optInd S k := by
      simp [setSum,hc,sum_sub_distrib,sum_add_distrib,char_sum,optInd,Option.elim,hj]
    have hk1 : optInd S k = 1 := by linarith [hfix z' hnew,hfix z hz']
    have hF : z' ∈ F := by
      refine (hm _).2 ⟨hnew,fun w hw => ?_⟩
      cases k with
      | none => simp [optInd,Option.elim] at hk1
      | some k =>
        have hkS : k ∈ S := by simpa [optInd,Option.elim] using hk1
        have hwj : w ≠ j := fun e => hw (e ▸ hj)
        have hwk : w ≠ k := fun e => hw (e ▸ hkS)
        simp [hc,CharVec,hwj,hwk,hout w hw]
    exact (deficit_step x z x' z' _ _ hpz hk hX hZ).2.not_ge (H z' hF)
  refine ⟨z,hz',fun j hj => le_antisymm ?_ (ge j hj),hout⟩
  by_contra! h
  have lt := sum_lt_sum ge ⟨j,hj,h⟩
  exact lt.ne ((hfix x hx).trans (hfix z hz').symm)
private lemma rankSpec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, rankMax mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, setSum x S ≤ rankMax mk i S p := by
  classical
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ FrictionAuction.box mk.s := by
    simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have memF (x) : x ∈ F ↔ x ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have extend (x) (hx : x ∈ demand mk i p) : ∃ y ∈ maxDemand mk i p, x ≤ y := by
    obtain ⟨y,hxy,hm⟩ := F.exists_le_maximal ((memF _).2 hx)
    exact ⟨y,⟨(memF _).1 hm.1,fun z hz h => le_antisymm (hm.2 ((memF _).2 hz) h) h⟩,hxy⟩
  let G := (boxFin mk.s).filter (fun x => x ∈ maxDemand mk i p)
  have memG (x) : x ∈ G ↔ x ∈ maxDemand mk i p := by
    simp only [G,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1.1
  obtain ⟨x,hx,_⟩ := (req_spec mk p i S).1
  obtain ⟨y,hy,_⟩ := extend x hx
  have hn : G.Nonempty := ⟨y,(memG _).2 hy⟩
  have he : rankMax mk i S p = G.sup' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨z,hz,hit⟩ := G.exists_mem_eq_sup' hn (fun y => setSum y S)
  refine ⟨⟨z,((memG _).1 hz).1,hit⟩,fun v hv => ?_⟩
  obtain ⟨w,hw,hle⟩ := extend v hv
  exact (sum_le_sum (fun j (_ : j ∈ S) => hle j)).trans (G.le_sup' _ ((memG _).2 hw))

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
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ A B : Finset M,
      A ⊆ posSupp d → B ⊆ univ \ posSupp d →
      rankMinTot mk (A ∪ B) (p + e • d) = rankMinTot mk A (p + e • d) + rankMinTot mk B p ∧
      rankMaxTot mk (A ∪ B) (p + e • d) = rankMinTot mk A (p + e • d) + rankMaxTot mk B p := by
  classical
  obtain ⟨a,ha,H⟩ := active_requirement_after_perturbation mk p d hp hd
  obtain ⟨b,hb,Hb⟩ := lemma_3_7 mk p d hp hd
  refine ⟨min a b,lt_min ha hb,fun e he heδ A B hA hB => ?_⟩
  let q := p + e • d
  let X := posSupp d
  have hpq : p ≤ q := fun j => le_add_of_nonneg_right (mul_nonneg he.le (hd j))
  have hq := hp.trans hpq
  have hBj (j) (hj : j ∈ B) : j ∉ X := (mem_sdiff.mp (hB hj)).2
  have touch j (hj : j ∈ B) : p j = q j := by
    have eq : d j = 0 := le_antisymm (not_lt.mp (fun h => hBj j hj (mem_filter.mpr ⟨mem_univ _,h⟩))) (hd j)
    simp [q,eq]
  have dis : Disjoint A B := disjoint_left.mpr (fun j hj hk => hBj j hk (hA hj))
  have joinAB (x : M → ℤ) : setSum x (A ∪ B) = setSum x A + setSum x B := sum_union dis
  have each (i : N) :
      rankMin mk i (A ∪ B) q = rankMin mk i A q + rankMin mk i B p ∧
      rankMax mk i (A ∪ B) q = rankMin mk i A q + rankMax mk i B p := by
    have tight (x) (hx : x ∈ demand mk i q) := (H e he (heδ.trans_le (min_le_left ..)) i x hx).2
    have Hsub := Hb e he (heδ.trans_le (min_le_right ..)) i
    have inc := (proposition_3_6 mk p q hp hpq B touch i).1
    have hmaxEq : rankMax mk i B p = rankMax mk i B q := by
      obtain ⟨x,hx,hit⟩ := (rankSpec mk q i B).1
      exact le_antisymm inc.2 (hit ▸ (rankSpec mk p i B).2 x (Hsub.1 hx))
    have hminEq : rankMin mk i B p = rankMin mk i B q := by
      obtain ⟨x,hx,hit⟩ := (minSpec mk q i B).1
      exact le_antisymm inc.1 (hit ▸ (minSpec mk p i B).2 x (Hsub.2 hx))
    rw [hminEq,hmaxEq]
    have minActive (z) (hz : z ∈ demand mk i q) : setSum z A ≤ rankMin mk i A q := by
      obtain ⟨y,hy,hyz⟩ := minBelow mk q i z hz
      have eq j (hj : j ∈ X) : y j = z j := by
        by_contra hn
        have hlt := sum_lt_sum (fun k (_ : k ∈ X) => hyz k) ⟨j,hj,lt_of_le_of_ne (hyz j) hn⟩
        exact hlt.ne ((tight y hy.1).trans (tight z hz).symm)
      exact (show setSum z A = setSum y A from sum_congr rfl fun j hj => (eq j (hA hj)).symm) ▸
        (minSpec mk q i A).2 y hy
    obtain ⟨x,hx,hxA⟩ := (minSpec mk q i A).1
    have mix (y) (hy : y ∈ demand mk i q) :
        ∃ z ∈ demand mk i q, setSum z (A ∪ B) = rankMin mk i A q + setSum y B ∧
          setSum z univ = setSum y univ := by
      obtain ⟨z,hz,H1,H2⟩ := mixDemand mk q hq i X _ tight x y hx.1 hy
      have e1 : setSum z A = setSum x A := sum_congr rfl fun j hj => H1 j (hA hj)
      have e2 : setSum z B = setSum y B := sum_congr rfl fun j hj => H2 j (hBj j hj)
      have e3 : setSum z (univ \ X) = setSum y (univ \ X) := sum_congr rfl fun j hj => H2 j (mem_sdiff.mp hj).2
      have full (v : M → ℤ) : setSum v (univ \ X) + setSum v X = setSum v univ := sum_sdiff (subset_univ _)
      exact ⟨z,hz,by rw [joinAB,e1,e2,hxA],by linarith [tight z hz,tight y hy,full z,full y]⟩
    constructor
    · apply le_antisymm
      · obtain ⟨z,hz,hit⟩ := (minSpec mk q i (A ∪ B)).1
        rw [hit,joinAB]
        exact add_le_add ((minSpec mk q i A).2 z hz) ((minSpec mk q i B).2 z hz)
      · obtain ⟨y,hy,hit⟩ := (minSpec mk q i B).1
        obtain ⟨z,hz,hzh,ht⟩ := mix y hy.1
        have hz' := (minExtreme mk i q hq z).mpr ⟨hz,fun w hw => ht ▸ ((minExtreme mk i q hq y).mp hy).2 w hw⟩
        linarith [(minSpec mk q i (A ∪ B)).2 z hz']
    · apply le_antisymm
      · obtain ⟨z,hz,hit⟩ := (rankSpec mk q i (A ∪ B)).1
        rw [hit,joinAB]
        exact add_le_add (minActive z hz) ((rankSpec mk q i B).2 z hz)
      · obtain ⟨y,hy,hit⟩ := (rankSpec mk q i B).1
        obtain ⟨z,hz,hzh,_⟩ := mix y hy
        linarith [(rankSpec mk q i (A ∪ B)).2 z hz]
  exact ⟨by simpa [rankMinTot,sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun i _ => (each i).1),
    by simpa [rankMaxTot,rankMinTot,sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun i _ => (each i).2)⟩
