-- Prove2me | solution 1 for FrictionAuction.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:51.047279+00:00
-- url     : https://prove2.me/submissions/7a0dc201-5423-4bfc-99e7-62f739971af1

import Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov
import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
import Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
import Theorems.hex_0a.hex_7b.Thm_DiscreteConvex_MConvexSetsB_mconvex_induces_submodular
import Theorems.hex_12.hex_6d.Thm_DiscreteConvex_MConvexSetsB_mconvex_hole_free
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

private lemma baseExchange {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) :
    DiscreteConvex.MConvexSetsB.ExchangeAxiomB (minDemand mk i p) := by
  classical
  let D := minDemand mk i p
  obtain ⟨b,hb,ht⟩ := (minSpec mk p i univ).1
  have total x (hx : x ∈ D) : setSum x univ = rankMin mk i univ p := by
    rw [ht]
    exact le_antisymm (((minExtreme mk i p hp x).mp hx).2 b hb.1)
      (((minExtreme mk i p hp b).mp hb).2 x hx.1)
  have exc : DiscreteConvex.MConvexSetsB.ExchangeAxiomB D := by
    intro x hx y hy j hj
    obtain ⟨k,hk,x',hx',y',hy',hX,hY⟩ := demandExchange mk i p p hp le_rfl x y hx.1 hy.1
      (some j) hj rfl
    have same : pad x none = pad y none := congrArg Neg.neg ((total x hx).trans (total y hy).symm)
    cases k with
    | none => exact (hk.ne same).elim
    | some k =>
      have eX : setSum x' univ = setSum x univ := by
        have := congrFun hX none
        simpa [pad,Option.elim,CharVec,setSum] using this
      have eY : setSum y' univ = setSum y univ := by
        have := congrFun hY none
        simpa [pad,Option.elim,CharVec,setSum] using this
      have hx'0 := (minExtreme mk i p hp x').mpr ⟨hx', fun w hw => eX ▸ ((minExtreme mk i p hp x).mp hx).2 w hw⟩
      have hy'0 := (minExtreme mk i p hp y').mpr ⟨hy', fun w hw => eY ▸ ((minExtreme mk i p hp y).mp hy).2 w hw⟩
      have hxEq : x' = (fun w => x w - DiscreteConvex.MConvexSetsB.CharVec j w + DiscreteConvex.MConvexSetsB.CharVec k w) := by
        ext w; simpa [pad,Option.elim,CharVec,DiscreteConvex.MConvexSetsB.CharVec] using congrFun hX (some w)
      have hyEq : y' = (fun w => y w + DiscreteConvex.MConvexSetsB.CharVec j w - DiscreteConvex.MConvexSetsB.CharVec k w) := by
        ext w; simpa [pad,Option.elim,CharVec,DiscreteConvex.MConvexSetsB.CharVec] using congrFun hY (some w)
      exact ⟨k,hk,hxEq ▸ hx'0,hyEq ▸ hy'0⟩
  exact exc
open FrictionAuction Finset
private lemma polyMem {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ) :
    x ∈ polyFinset R ↔ x ∈ polymatroid R := by
  classical
  simp only [polyFinset,mem_filter,and_iff_right_iff_imp]
  intro h
  simp only [Fintype.mem_piFinset,mem_Icc]
  exact fun j => ⟨h.1 j,by simpa [setSum] using h.2 {j}⟩

private lemma extendPoly {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ)
    (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B) (x : M → ℤ) (hx : x ∈ polymatroid R)
    (hzero : R ∅ = 0) : ∃ b ∈ basePoly R, x ≤ b := by
  classical
  obtain ⟨b,hxb,hm⟩ := (polyFinset R).exists_le_maximal ((polyMem _ _).2 hx)
  have hb := (polyMem _ _).1 hm.1
  refine ⟨b,⟨hb,?_⟩,hxb⟩
  have cover j : ∃ A : Finset M, j ∈ A ∧ setSum b A = R A := by
    by_contra! hn
    let b' := fun k => b k + if k = j then 1 else 0
    have ge : b ≤ b' := fun k => le_add_of_nonneg_right (by dsimp; split <;> norm_num)
    have h' : b' ∈ polymatroid R := by
      refine ⟨fun k => (hb.1 k).trans (ge k),fun S => ?_⟩
      have he : setSum b' S = setSum b S + if j ∈ S then 1 else 0 := by simp [setSum,b',sum_add_distrib]
      rw [he]
      by_cases hj : j ∈ S
      · rw [if_pos hj]; have := hn S hj; have := hb.2 S; omega
      · simpa [hj] using hb.2 S
    have hle := hm.2 ((polyMem _ _).2 h') ge j
    simp [b'] at hle
  have closed (A B : Finset M) (ha : setSum b A = R A) (hb' : setSum b B = R B) :
      setSum b (A ∪ B) = R (A ∪ B) := by
    have mod : setSum b (A ∪ B) + setSum b (A ∩ B) = setSum b A + setSum b B := sum_union_inter ..
    linarith [subm A B,hb.2 (A ∩ B),hb.2 (A ∪ B)]
  choose A hA hR using cover
  have allS (T : Finset M) : setSum b (T.biUnion A) = R (T.biUnion A) := by
    induction T using Finset.induction_on with
    | empty => simp [setSum,hzero]
    | insert j T hj ih => rw [biUnion_insert]; exact closed _ _ (hR j) ih
  have he : univ.biUnion A = univ := by
    apply eq_univ_of_forall
    intro j; exact mem_biUnion.mpr ⟨j,mem_univ _,hA j⟩
  simpa [he] using allS univ
open FrictionAuction Finset DiscreteConvex.MConvexFunctions

private def lin {M G : Type} [Fintype M] [AddCommGroup G] (v : M → G) (x : M → ℤ) : G :=
  ∑ j, x j • v j

private lemma lin_exchange {M G : Type} [Fintype M] [DecidableEq M] [AddCommGroup G]
    (v : M → G) (x : M → ℤ) (j k : M) :
    lin v (fun w => x w - CharVec j w + CharVec k w) = lin v x - v j + v k ∧
    lin v (fun w => x w + CharVec j w - CharVec k w) = lin v x + v j - v k := by
  have he (j : M) : (∑ w, CharVec j w • v w) = v j := by simp [CharVec,ite_smul]
  simp [lin,add_zsmul,sub_zsmul,sum_add_distrib,sum_sub_distrib,he,sub_eq_add_neg]

private lemma commonBest {M G : Type} [Fintype M] [DecidableEq M] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (B : Finset (M → ℤ)) (hn : B.Nonempty)
    (exc : ∀ x ∈ B, ∀ y ∈ B, ∀ j, y j < x j → ∃ k, x k < y k ∧
      (fun w => x w - CharVec j w + CharVec k w) ∈ B ∧
      (fun w => y w + CharVec j w - CharVec k w) ∈ B)
    (total : ∀ x ∈ B, ∀ y ∈ B, setSum x univ = setSum y univ)
    (w : M → G) (c : M → ℝ) (order : ∀ j k, c j < c k → w k ≤ w j) :
    ∃ b ∈ B, (∀ z ∈ B, lin w z ≤ lin w b) ∧ ∀ z ∈ B, lin c b ≤ lin c z := by
  classical
  obtain ⟨v,hv,hbest⟩ := B.exists_max_image (lin w) hn
  let F := B.filter (fun z => lin w z = lin w v)
  obtain ⟨b,hb,hc⟩ := F.exists_min_image (lin c) ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hbB,hval⟩ := mem_filter.mp hb
  refine ⟨b,hbB,fun z hz => hval ▸ hbest z hz,?_⟩
  obtain ⟨u,hu,huMin⟩ := B.exists_min_image (lin c) hn
  let D := B.filter (fun z => lin c z = lin c u)
  let dist := fun y : M → ℤ => ∑ j, max (b j - y j) 0
  obtain ⟨y,hy,hd⟩ := D.exists_min_image dist ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hyB,hyVal⟩ := mem_filter.mp hy
  suffices b = y by simpa [this,hyVal] using huMin
  by_contra hne
  obtain ⟨j,hj⟩ : ∃ j, y j < b j := by
    by_contra! h
    have neq : ∃ j, b j < y j := by
      by_contra! h'; exact hne (le_antisymm h h')
    obtain ⟨j,hj⟩ := neq
    exact (sum_lt_sum (fun j (_ : j ∈ univ) => h j) ⟨j,mem_univ _,hj⟩).ne (total b hbB y hyB)
  obtain ⟨k,hk,hb',hy'⟩ := exc b hbB y hyB j hj
  let b' := fun t => b t - CharVec j t + CharVec k t
  let y' := fun t => y t + CharVec j t - CharVec k t
  have cw : c j ≤ c k := by
    by_contra! h
    have H := order k j h
    have wh : lin w b ≤ lin w b' := by
      change _ ≤ lin w (fun t => b t - CharVec j t + CharVec k t)
      rw [(lin_exchange w b j k).1]
      simpa only [sub_add_cancel] using add_le_add_right H (lin w b - w j)
    have hbF : b' ∈ F := mem_filter.mpr ⟨hb',le_antisymm (hbest _ hb') (hval ▸ wh)⟩
    have hcb := hc b' hbF
    change lin c b ≤ lin c (fun t => b t - CharVec j t + CharVec k t) at hcb
    rw [(lin_exchange c b j k).1] at hcb
    linarith
  have hyc : lin c y' ≤ lin c y := by
    change lin c (fun t => y t + CharVec j t - CharVec k t) ≤ _
    rw [(lin_exchange c y j k).2]; linarith
  have hyD : y' ∈ D := mem_filter.mpr ⟨hy',le_antisymm (hyVal ▸ hyc) (huMin _ hy')⟩
  have hdist (t) : max (b t - y' t) 0 = max (b t - y t) 0 - CharVec j t := by
    have hjk : j ≠ k := fun eq => (eq ▸ hj).not_gt hk
    by_cases ht : t = j
    · subst t; simp [y',CharVec,hjk]; omega
    · by_cases ht' : t = k
      · subst t; simp [y',CharVec,ht]; omega
      · simp [y',CharVec,ht,ht']
  have hsum : ∑ t, CharVec j t = 1 := by simp [CharVec]
  have impossible := hd y' hyD
  simp only [dist,hdist,sum_sub_distrib,hsum] at impossible
  omega
private noncomputable def hfun {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (z : M → ℝ) :=
  finMax (polyFinset (fun S => rankMin mk i S p)) (lin (fun j => 1 - z j))

private lemma obj0 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p z : M → ℝ) : l0Obj mk p z = ∑ i, hfun mk p i z + ∑ j, (mk.s j : ℝ) * z j := by
  simp only [l0Obj,hfun,lin,zsmul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  funext x
  simp [lin,zsmul_eq_mul,mul_comm]

private lemma hmax {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (hp : 0 ≤ p) (z : M → ℝ) (hz : ∀ j, z j ≤ 1) (S : Finset M)
    (hS : ∀ j ∉ S, ∀ k ∈ S, z j ≤ z k) :
    ∃ b ∈ minDemand mk i p, lin (fun j => 1 - z j) b = hfun mk p i z ∧
      setSum b (univ \ S) = rankMin mk i (univ \ S) p := by
  classical
  let B := (boxFin mk.s).filter (fun x => x ∈ minDemand mk i p)
  have memB x : x ∈ B ↔ x ∈ minDemand mk i p := by
    simp only [B,mem_filter,and_iff_right_iff_imp]
    intro h
    simpa [boxFin,Fintype.mem_piFinset,FrictionAuction.box] using h.1.1
  obtain ⟨a,ha,eq⟩ := (minSpec mk p i ∅).1
  have R0 : rankMin mk i ∅ p = 0 := by simp [eq,setSum]
  obtain ⟨hbase,subm⟩ := minimal_demand_base mk p hp i
  have exc := baseExchange mk p hp i
  let c := fun j => if j ∈ S then (0:ℝ) else -1
  obtain ⟨b,hb,hm,hc⟩ := commonBest B ⟨a,(memB _).2 ha⟩ (fun x hx y hy j hj => by
    obtain ⟨k,hk,H,K⟩ := exc x ((memB x).1 hx) y ((memB y).1 hy) j hj
    exact ⟨k,hk,(memB _).2 H,(memB _).2 K⟩)
    (fun x hx y hy => by
      have H := hbase ▸ (memB _).1 hx
      have K := hbase ▸ (memB _).1 hy
      exact H.2.trans K.2.symm) (fun j => 1 - z j) c (fun j k h => by
      by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> norm_num [c,hj,hk] at h
      exact sub_le_sub_left (hS j hj k hk) 1)
  have hbaseB := hbase ▸ (memB _).1 hb
  let F := polyFinset (fun S => rankMin mk i S p)
  have hmem : b ∈ F := (polyMem _ _).2 hbaseB.1
  have hn : F.Nonempty := ⟨b,hmem⟩
  refine ⟨b,(memB _).1 hb,?_,?_⟩
  · apply le_antisymm
    · rw [hfun,finMax,dif_pos hn]; exact F.le_sup' _ hmem
    · rw [hfun,finMax,dif_pos hn]
      apply Finset.sup'_le
      intro x hx
      obtain ⟨y,hy,hxy⟩ := extendPoly _ subm x ((polyMem _ _).1 hx) R0
      apply le_trans _ (hm y ((memB _).2 (hbase.symm ▸ hy)))
      apply sum_le_sum
      intro j _
      simp only [zsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxy j) (sub_nonneg.mpr (hz j))
  · obtain ⟨y,hy,hit⟩ := (minSpec mk p i (univ \ S)).1
    apply le_antisymm ((minSpec mk p i _).2 _ ((memB _).1 hb))
    rw [hit]
    have H := hc y ((memB _).2 hy)
    have eq (a : M → ℤ) : lin c a = -((setSum a (univ \ S) : ℤ) : ℝ) := by
      have hc j : c j = if j ∈ univ \ S then (-1:ℝ) else 0 := by by_cases h : j ∈ S <;> simp [c,h]
      simp only [lin,hc,zsmul_eq_mul,mul_ite,mul_neg_one,mul_zero,Finset.sum_ite_mem,univ_inter,Finset.sum_neg_distrib,setSum,Int.cast_sum]
    rw [eq,eq] at H
    exact_mod_cast (neg_le_neg_iff.mp H)

private lemma scoreInd {M : Type} [Fintype M] [DecidableEq M] (S : Finset M) (b : M → ℤ) :
    lin (fun j => 1 - chiR S j) b = (setSum b (univ \ S) : ℝ) := by
  have he j : (1 - chiR S j) = if j ∈ univ \ S then (1:ℝ) else 0 := by
    by_cases h : j ∈ S <;> simp [chiR,h]
  simp only [lin,he,setSum,zsmul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem,univ_inter,Int.cast_sum]

private lemma hind {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (i : N) (p : M → ℝ) (hp : 0 ≤ p) (S : Finset M) :
    hfun mk p i (chiR S) = (rankMin mk i (univ \ S) p : ℝ) := by
  classical
  obtain ⟨b,hb,hm,hit⟩ := hmax mk i p hp (chiR S) (fun j => by by_cases h : j ∈ S <;> simp [chiR,h]) S
    (fun j hj k hk => by simp [chiR,hj,hk])
  rw [← hm,← hit]
  exact scoreInd S b

private lemma indVal {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (S : Finset M) :
    l0Obj mk p (chiR S) = ((∑ i, rankMin mk i univ p) - overDemand mk S p : ℤ) := by
  rw [obj0]
  simp_rw [hind mk _ p hp S]
  simp [overDemand,requirement_rank_complement mk p hp,chiR,setSum,Finset.sum_sub_distrib,mul_ite]
  ring

private lemma layer {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (S : Finset M) (z z' : M → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hz' : ∀ j, z' j ≤ 1)
    (hs : ∀ j ∉ S, ∀ k ∈ S, z' j ≤ z' k)
    (hz : ∀ j, z j = c * chiR S j + (1-c) * z' j) :
    c * l0Obj mk p (chiR S) + (1-c) * l0Obj mk p z' ≤ l0Obj mk p z := by
  have each i : c * hfun mk p i (chiR S) + (1-c)*hfun mk p i z' ≤ hfun mk p i z := by
    obtain ⟨b,hb,hm,hit⟩ := hmax mk i p hp z' hz' S hs
    have hpB := (minimal_demand_base mk p hp i).1 ▸ hb
    have hbF := (polyMem _ _).2 hpB.1
    have hle : lin (fun j => 1-z j) b ≤ hfun mk p i z := by
      rw [hfun,finMax,dif_pos ⟨_,hbF⟩]
      exact Finset.le_sup' _ hbF
    apply le_trans _ hle
    apply le_of_eq
    rw [hind mk i p hp,← hit,← scoreInd,← hm]
    unfold lin
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [hz]
    simp only [zsmul_eq_mul]
    ring
  have su : c * (∑ j, (mk.s j : ℝ) * chiR S j) + (1-c)*(∑ j, (mk.s j : ℝ)*z' j) =
      ∑ j, (mk.s j : ℝ)*z j := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [hz]; ring
  have H := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at H
  simp only [obj0,mul_add]
  linarith only [H,su]

private lemma clipped {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p z : M → ℝ) : l0Obj mk p (fun j => min (z j) 1) ≤ l0Obj mk p z := by
  classical
  have each (i : N) : hfun mk p i (fun j => min (z j) 1) ≤ hfun mk p i z := by
    let R := fun S => rankMin mk i S p
    let F := polyFinset R
    obtain ⟨u,hu,hit⟩ := (minSpec mk p i ∅).1
    have hzero : (0 : M → ℤ) ∈ F := (polyMem _ _).2 ⟨fun _ => le_rfl,fun S =>
      (show setSum (0 : M → ℤ) S ≤ setSum u S by
        exact sum_le_sum fun j _ => (hu.1.1 j).1).trans ((minSpec mk p i S).2 u hu)⟩
    have hn : F.Nonempty := ⟨0,hzero⟩
    rw [hfun,hfun,finMax,finMax,dif_pos hn,dif_pos hn]
    apply Finset.sup'_le
    intro x hx
    let y := fun j => if z j ≤ 1 then x j else 0
    have hP := (polyMem _ _).1 hx
    have hxy j : y j ≤ x j := by dsimp [y]; split <;> first | exact le_rfl | exact hP.1 j
    have hy : y ∈ F := (polyMem _ _).2 ⟨fun j => by dsimp [y]; split <;> first | exact hP.1 j | exact le_rfl,
        fun S => (sum_le_sum (fun j (_ : j ∈ S) => hxy j)).trans (hP.2 S)⟩
    apply le_trans _ (F.le_sup' _ hy)
    apply sum_le_sum
    intro j _
    by_cases h : z j ≤ 1
    · simp [y,h,min_eq_left h]
    · simp [y,h,min_eq_right (le_of_not_ge h)]
  rw [obj0,obj0]
  exact add_le_add (sum_le_sum fun i _ => each i) (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by exact_mod_cast mk.s_nonneg j))

private lemma peel {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (X : Finset M) (hX : IsMinMaxOverDemanded mk p X)
    (z : M → ℝ) (hn : 0 ≤ z) (hu : ∀ j, z j ≤ 1) :
    l0Obj mk p (chiR X) ≤ l0Obj mk p z ∧
      (l0Obj mk p z = l0Obj mk p (chiR X) → ∀ j ∈ X, z j = 1) := by
  classical
  let S := univ.filter fun j => 0 < z j
  have memS j : j ∈ S ↔ 0 < z j := by simp [S]
  have Hoff j (hj : j ∉ S) : z j = 0 := le_antisymm (le_of_not_gt (fun h => hj ((memS j).2 h))) (hn j)
  have ind (A : Finset M) : l0Obj mk p (chiR X) ≤ l0Obj mk p (chiR A) := by
    rw [indVal mk p hp,indVal mk p hp]
    exact_mod_cast sub_le_sub_left (hX.1 A) _
  have tie (A : Finset M) (h : l0Obj mk p (chiR A) = l0Obj mk p (chiR X)) : X ⊆ A := by
    rw [indVal mk p hp,indVal mk p hp,Int.cast_inj] at h
    exact hX.2 A (fun B => (hX.1 B).trans (by omega))
  by_cases hb : ∀ j ∈ S, z j = 1
  · have H : z = chiR S := by ext j; by_cases h : j ∈ S <;> simp [chiR,h,hb,Hoff]
    rw [H]
    exact ⟨ind S,fun h j hj => by simp [chiR,tie S h hj]⟩
  · push_neg at hb
    obtain ⟨k,hk,hk'⟩ := hb
    obtain ⟨a,ha,ham⟩ := S.exists_min_image z ⟨k,hk⟩
    let c := z a
    have hc : 0 < c := (memS a).1 ha
    have hc1 : c < 1 := (ham k hk).trans_lt (lt_of_le_of_ne (hu k) hk')
    let zz := fun j => (z j - c * chiR S j)/(1-c)
    have off j (hj : j ∉ S) : zz j = 0 := by simp [zz,chiR,hj,Hoff j hj]
    have on j (hj : j ∈ S) : zz j = (z j - c)/(1-c) := by simp [zz,chiR,hj]
    have hn' : 0 ≤ zz := by
      intro j
      by_cases h : j ∈ S
      · rw [on j h]; exact div_nonneg (sub_nonneg.mpr (ham j h)) (by linarith)
      · rw [off j h]; exact le_rfl
    have hu' j : zz j ≤ 1 := by
      by_cases h : j ∈ S
      · rw [on j h,div_le_iff₀ (by linarith : 0 < 1-c)]; linarith [hu j]
      · rw [off j h]; norm_num
    have hv j : z j = c * chiR S j + (1-c) * zz j := by
      dsimp [zz]; field_simp [(by linarith : 1-c ≠ 0)]; ring
    have HH := peel mk p hp X hX zz hn' hu'
    have HL := layer mk p hp S z zz c hc.le hc1.le hu' (fun j hj k _ => off j hj ▸ hn' k) hv
    have I := ind S
    constructor
    · nlinarith only [HL,mul_le_mul_of_nonneg_left I hc.le,mul_le_mul_of_nonneg_left HH.1 (sub_nonneg.mpr hc1.le)]
    · intro eq j hj
      have iEq : l0Obj mk p (chiR S) = l0Obj mk p (chiR X) := by
        apply le_antisymm _ I
        by_contra! h
        nlinarith only [HL,eq,mul_lt_mul_of_pos_left h hc,mul_le_mul_of_nonneg_left HH.1 (sub_nonneg.mpr hc1.le)]
      have zEq : l0Obj mk p zz = l0Obj mk p (chiR X) := by
        apply le_antisymm _ HH.1
        by_contra! h
        rw [iEq] at HL
        nlinarith only [HL,eq,mul_lt_mul_of_pos_left h (sub_pos.mpr hc1)]
      have h := hv j
      rw [HH.2 zEq j hj] at h
      simpa [chiR,tie S iEq hj] using h
termination_by (univ.filter (fun j => 0 < z j)).card
decreasing_by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun j hj => ?_,?_⟩
  · by_contra h
    have hpos : 0 < zz j := (mem_filter.mp hj).2
    rw [off j h] at hpos
    exact lt_irrefl _ hpos
  · intro h
    have hmem : a ∈ univ.filter (fun j => 0 < zz j) := h ▸ ha
    have hpos := (mem_filter.mp hmem).2
    simp [on a ha,c] at hpos

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs) :
    (∀ z : M → ℝ, (∀ j, 0 ≤ z j) → l0Obj mk p (chiR Xs) ≤ l0Obj mk p z) ∧
      ∀ z : M → ℝ, (∀ j, 0 ≤ z j) → (∀ z' : M → ℝ, (∀ j, 0 ≤ z' j) → l0Obj mk p z ≤ l0Obj mk p z') →
        chiR Xs ≤ z := by
  have H (z : M → ℝ) (hn : 0 ≤ z) := peel mk p hp Xs hXs (fun j => min (z j) 1)
    (fun j => le_min (hn j) (by norm_num)) (fun j => min_le_right ..)
  refine ⟨fun z hn => (H z hn).1.trans (clipped mk p z),?_⟩
  intro z hn hm j
  by_cases hj : j ∈ Xs
  · have eq := le_antisymm ((clipped mk p z).trans (hm _ (fun k => by by_cases h : k ∈ Xs <;> simp [chiR,h]))) (H z hn).1
    have he := (H z hn).2 eq j hj
    simpa [chiR,hj] using (he ▸ min_le_left (z j) 1 : (1:ℝ) ≤ z j)
  · simpa [chiR,hj] using hn j
