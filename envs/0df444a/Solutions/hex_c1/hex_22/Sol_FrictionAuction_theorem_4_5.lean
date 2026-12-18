-- Prove2me | solution 1 for FrictionAuction.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:22.321339+00:00
-- url     : https://prove2.me/submissions/8e4ce308-1f13-48bd-96f9-98d9d59fd48f

import Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
import Theorems.hex_6c.hex_12.Thm_FrictionAuction_theorem_4_3
import Theorems.hex_5e.hex_41.Thm_FrictionAuction_lemma_3_7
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
private lemma polyBest {M G : Type} [Fintype M] [DecidableEq M] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (R : Finset M → ℤ) (subm : ∀ A B, R (A ∪ B) + R (A ∩ B) ≤ R A + R B)
    (R0 : R ∅ = 0) (B : Finset (M → ℤ)) (hn : B.Nonempty)
    (hB : ∀ b, b ∈ B ↔ b ∈ basePoly R)
    (exc : ∀ x ∈ B, ∀ y ∈ B, ∀ j, y j < x j → ∃ k, x k < y k ∧
      (fun w => x w - CharVec j w + CharVec k w) ∈ B ∧ (fun w => y w + CharVec j w - CharVec k w) ∈ B)
    (v : M → G) (c : M → ℝ) (order : ∀ j k, c j < c k → v k ≤ v j) :
    ∃ x ∈ polyFinset R, (∀ z ∈ polyFinset R, lin v z ≤ lin v x) ∧ ∃ b ∈ B, x ≤ b ∧
      ∀ z ∈ B, lin c b ≤ lin c z := by
  classical
  let w := fun j => max (v j) 0
  have tot x (hx : x ∈ B) y (hy : y ∈ B) : setSum x univ = setSum y univ :=
    ((hB _).1 hx).2.trans ((hB _).1 hy).2.symm
  obtain ⟨b,hb,hm,hc⟩ := commonBest B hn exc tot w c (fun j k h => max_le_max_right _ (order j k h))
  have hbP := ((hB _).1 hb).1
  let x := fun j => if 0 ≤ v j then b j else 0
  have hxb : x ≤ b := fun j => by dsimp [x]; split <;> first | exact le_rfl | exact hbP.1 j
  have hx : x ∈ polymatroid R := ⟨fun j => by dsimp [x]; split <;> first | exact hbP.1 j | exact le_rfl,
    fun S => (sum_le_sum (fun j (_ : j ∈ S) => hxb j)).trans (hbP.2 S)⟩
  have same : lin v x = lin w b := by
    apply sum_congr rfl
    intro j _
    by_cases h : 0 ≤ v j
    · simp [x,w,h,max_eq_left h]
    · simp [x,w,h,max_eq_right (le_of_not_ge h)]
  refine ⟨x,(polyMem _ _).2 hx,fun z hz => ?_,b,hb,hxb,hc⟩
  obtain ⟨a,ha,hza⟩ := extendPoly R subm z ((polyMem _ _).1 hz) R0
  rw [same]
  apply le_trans _ (hm a ((hB _).2 ha))
  apply sum_le_sum
  intro j _
  calc
    z j • v j ≤ z j • w j := by gcongr <;> first | exact ((polyMem _ _).1 hz).1 j | exact le_max_left (v j) 0
    _ ≤ a j • w j := by gcongr <;> first | exact hza j | exact le_max_right (v j) 0
open FrictionAuction Finset Filter Topology
private lemma affineRight (q : ℝ → ℝ) (hp : IsPiecewiseLinear q) (p : ℝ) (hn : 0 ≤ p) :
    ∃ t > p, ∀ y ∈ Set.Ico p t, q y = q p + rderiv q p * (y-p) := by
  classical
  obtain ⟨K,b,a,c,b0,hm,H⟩ := hp
  let F := univ.filter (fun k => b k ≤ p)
  have hF : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,b0 ▸ hn⟩⟩
  let k := F.max' hF
  have hk : b k ≤ p := (mem_filter.mp (F.max'_mem hF)).2
  obtain ⟨t,ht,Ht⟩ : ∃ t > p, ∀ y ∈ Set.Ico p t, q y = a k * y + c k := by
    by_cases hnext : k.val + 1 < K+1
    · let j : Fin (K+1) := ⟨k.val+1,hnext⟩
      have hlt : p < b j := by
        by_contra! hj
        have hle : j ≤ k := F.le_max' j (mem_filter.mpr ⟨mem_univ _,hj⟩)
        exact (show k < j by exact Nat.lt_succ_self _).not_ge hle
      exact ⟨b j,hlt,fun y hy => H k y (hk.trans hy.1) (fun _ => hy.2.le)⟩
    · exact ⟨p+1,by linarith,fun y hy => H k y (hk.trans hy.1) (fun h => (hnext h).elim)⟩
  have hder : HasDerivWithinAt q (a k) (Set.Ici p) p := by
    have h : HasDerivAt (fun y : ℝ => a k * y + c k) (a k) p := by
      simpa using ((hasDerivAt_id p).const_mul (a k)).add_const (c k)
    apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ Set.self_mem_Ici
    filter_upwards [Ico_mem_nhdsGE ht] with y hy using Ht y hy
  refine ⟨t,ht,fun y hy => ?_⟩
  rw [Ht y hy,Ht p ⟨le_rfl,ht⟩,rderiv,hder.derivWithin (uniqueDiffWithinAt_Ici p)]
  ring

private lemma localCosts {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 ≤ e → e < δ → ∀ (i : N) (j : M),
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
  have each (i : N) (j : M) : ∀ᶠ e : ℝ in 𝓝[≥] 0,
      mk.q i j ((p + e • d) j) = mk.q i j (p j) + e * (rderiv (mk.q i j) (p j) * d j) := by
    obtain ⟨t,ht,H⟩ := affineRight _ (mk.q_pl i j) _ (hp j)
    have hcont : Continuous (fun e : ℝ => p j + e * d j) := by fun_prop
    have h : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), p j + e * d j < t :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using ht)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e hlt he
    change 0 ≤ e at he
    have eq := H _ ⟨le_add_of_nonneg_right (mul_nonneg he (hd j)),hlt⟩
    change mk.q i j (p j + e * d j) = _
    rw [eq]; ring
  have H := eventually_all.mpr (fun i => eventually_all.mpr (each i))
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H
  exact ⟨δ,hδ,fun e he heδ => h ⟨he,heδ⟩⟩
private lemma slope_pos (q : ℝ → ℝ) (hp : IsPiecewiseLinear q) (hm : StrictMonoOn q (Set.Ici 0))
    (p : ℝ) (hn : 0 ≤ p) : 0 < rderiv q p := by
  obtain ⟨t,ht,H⟩ := affineRight q hp p hn
  obtain ⟨u,hu,hut⟩ := exists_between ht
  have h := hm hn (hn.trans hu.le) hu
  rw [H u ⟨hu.le,hut⟩] at h
  exact pos_of_mul_pos_left (by linarith : 0 < rderiv q p * (u-p)) (sub_nonneg.mpr hu.le)

private lemma sortSlopes {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (X Y : Finset M) (t : M → ℝ) (z : M → ℝ ×ₗ ℝ)
    (hz : ∀ j, z j = toLex ((if j ∈ X then 1 else 0),t j))
    (d : M → ℝ) (hd : ∀ j, d j = if j ∈ X then Real.exp (t j) else 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ ξ : ℝ, 0 < ξ → ξ < τ → ∀ i : N, ∀ j k : M,
      rderiv (mk.q i j) (p j) * d j < rderiv (mk.q i k) (p k) * d k →
        lexW mk p i k - (z k - if k ∈ Y then toLex ((0:ℝ),ξ) else 0) ≤
          lexW mk p i j - (z j - if j ∈ Y then toLex ((0:ℝ),ξ) else 0) := by
  let s := fun i j => rderiv (mk.q i j) (p j)
  have hs i j : 0 < s i j := slope_pos _ (mk.q_pl i j) (mk.q_strictMono i j) _ (hp j)
  have each (i : N) (j k : M) : ∀ᶠ ξ : ℝ in 𝓝 0, s i j * d j < s i k * d k →
      lexW mk p i k - (z k - if k ∈ Y then toLex ((0:ℝ),ξ) else 0) ≤
        lexW mk p i j - (z j - if j ∈ Y then toLex ((0:ℝ),ξ) else 0) := by
    by_cases h : s i j * d j < s i k * d k
    swap
    · exact Eventually.of_forall fun _ hh => (h hh).elim
    have hk : k ∈ X := by
      by_contra hn
      have hnn : 0 ≤ d j := by rw [hd]; split <;> positivity
      rw [hd k,if_neg hn,mul_zero] at h
      exact h.not_ge (mul_nonneg (hs i j).le hnn)
    by_cases hj : j ∈ X
    · rw [hd j,hd k,if_pos hj,if_pos hk] at h
      have Hlog := Real.strictMonoOn_log (mul_pos (hs i j) (Real.exp_pos _)) (mul_pos (hs i k) (Real.exp_pos _)) h
      rw [Real.log_mul (hs i j).ne' (Real.exp_pos _).ne',Real.log_mul (hs i k).ne' (Real.exp_pos _).ne',
        Real.log_exp,Real.log_exp] at Hlog
      let f := fun (j : M) (ξ : ℝ) => -Real.log (s i j) - (t j - if j ∈ Y then ξ else 0)
      have cont (j) : Continuous (f j) := by by_cases h : j ∈ Y <;> simp [f,h] <;> fun_prop
      have heq : f k 0 < f j 0 := by simp [f]; linarith
      filter_upwards [(cont k).continuousAt.eventually_lt (cont j).continuousAt heq] with ξ hξ _
      apply Prod.Lex.le_iff.mpr
      right
      by_cases h1 : j ∈ Y <;> by_cases h2 : k ∈ Y <;>
        simpa [lexW,hz,hj,hk,h1,h2,f,s] using hξ.le
    · exact Eventually.of_forall fun ξ _ => Prod.Lex.le_iff.mpr (Or.inl (by
        by_cases h1 : j ∈ Y <;> by_cases h2 : k ∈ Y <;> norm_num [lexW,hz,hj,hk,h1,h2]))
  have hall := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (each i j)
  obtain ⟨τ,hτ,H⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨τ,hτ,fun ξ hξ hξ' => H (by simpa [Real.dist_eq,abs_of_pos hξ] using hξ')⟩
open FrictionAuction Finset
private def shift {M : Type} [DecidableEq M] (Y : Finset M) (ξ : ℝ) (j : M) : ℝ ×ₗ ℝ :=
  if j ∈ Y then toLex ((0:ℝ),ξ) else 0
private def infLex : ℝ →+ ℝ ×ₗ ℝ where
  toFun t := toLex ((0:ℝ),t)
  map_zero' := rfl
  map_add' a b := by change ((0:ℝ), a + b) = (0+0,a+b); simp
private lemma slopeSum {M : Type} [Fintype M] [DecidableEq M] (Y : Finset M) (ξ : ℝ) (x : M → ℤ) :
    lin (shift Y ξ) x = infLex (ξ * (setSum x Y : ℝ)) := by
  have one j : x j • shift Y ξ j = infLex (if j ∈ Y then ξ * (x j : ℝ) else 0) := by
    by_cases h : j ∈ Y
    · rw [shift,if_pos h,if_pos h]
      change x j • infLex ξ = _
      rw [← map_zsmul]; congr 1; simp [mul_comm]
    · simp [shift,h]
  unfold lin
  simp_rw [one]
  rw [← map_sum]
  congr 1
  simp [setSum,mul_sum]
private lemma compareBuyer {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p q : M → ℝ) (hp : 0 ≤ p) (i : N) (Y : Finset M) (ξ e : ℝ) (hξ : 0 ≤ ξ) (he : 0 ≤ e)
    (z : M → ℝ ×ₗ ℝ) (c : M → ℝ)
    (Hc : ∀ j, mk.q i j (q j) = mk.q i j (p j) + e * c j)
    (Hl : demand mk i q ⊆ demand mk i p ∧ minDemand mk i q ⊆ minDemand mk i p)
    (order : ∀ j k, c j < c k → lexW mk p i k - (z k - shift Y ξ k) ≤ lexW mk p i j - (z j - shift Y ξ j)) :
    let F := polyFinset (fun S => rankMin mk i S p)
    finMax F (lin (fun j => lexW mk p i j - (z j - shift Y ξ j))) ≤
      finMax F (lin (fun j => lexW mk p i j - z j)) + infLex (ξ * (rankMin mk i Y q : ℝ)) := by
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
  let v := fun j => lexW mk p i j - (z j - shift Y ξ j)
  obtain ⟨x,hx,hxm,b,hb,hxb,hm⟩ := polyBest (fun S => rankMin mk i S p) subm R0 B ⟨a,(memB a).2 ha⟩
    (fun b => by rw [memB,hbase]) (fun x hx y hy j hj => by
      obtain ⟨k,hk,H,K⟩ := exc x ((memB x).1 hx) y ((memB y).1 hy) j hj
      exact ⟨k,hk,(memB _).2 H,(memB _).2 K⟩) v c order
  have Hb := (memB _).1 hb
  obtain ⟨u,hu,_⟩ := (minSpec mk q i Y).1
  have hu' := Hl.2 hu
  have same := le_antisymm (hu'.1.2 b Hb.1.1) (Hb.1.2 u hu'.1.1)
  have changeU (a : M → ℤ) : utility mk i a q = utility mk i a p - e * lin c a := by
    unfold utility lin
    simp only [Hc,add_mul,mul_assoc,sum_add_distrib,← mul_sum,zsmul_eq_mul]
    rw [show (∑ j, c j * (a j : ℝ)) = ∑ j, (a j : ℝ) * c j by simp_rw [mul_comm]]
    ring
  have better : utility mk i u q ≤ utility mk i b q := by
    rw [changeU,changeU,same]
    linarith only [mul_le_mul_of_nonneg_left (hm u ((memB _).2 hu')) he]
  have hbq : b ∈ minDemand mk i q :=
    ⟨⟨Hb.1.1,fun a ha => (hu.1.2 a ha).trans better⟩,fun a ha h => Hb.2 a (Hl.1 ha) h⟩
  have hxy : setSum x Y ≤ rankMin mk i Y q :=
    (sum_le_sum (fun j (_ : j ∈ Y) => hxb j)).trans ((minSpec mk q i Y).2 _ hbq)
  let F := polyFinset (fun S => rankMin mk i S p)
  have hn : F.Nonempty := ⟨_,hx⟩
  let old := fun j => lexW mk p i j - z j
  have Hmax : finMax F (lin v) = lin v x :=
    (dif_pos hn).trans (le_antisymm (Finset.sup'_le _ _ (fun a ha => hxm a ha)) (F.le_sup' _ hx))
  have Hold : lin old x ≤ finMax F (lin old) := by rw [finMax,dif_pos hn]; exact F.le_sup' _ hx
  change finMax F (lin v) ≤ _
  rw [Hmax]
  have ev : lin v x = lin old x + lin (shift Y ξ) x := by
    simp [lin,v,old,sub_sub_eq_add_sub,sub_eq_add_neg,add_assoc,add_comm,add_left_comm,smul_add,mul_add,sum_add_distrib]
  rw [ev,slopeSum]
  apply add_le_add Hold
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) hξ⟩)

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs)
    (zs : M → ℝ ×ₗ ℝ) (hzs : IsD2MinimalSol mk p zs) (X₀ : Finset M) (ds : M → ℝ)
    (hds : IsAlg2Output mk p X₀ ds) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ X ⊆ Xs, X.Nonempty → ∃ τ : ℝ, 0 < τ ∧ ∀ ξ : ℝ, 0 < ξ → ξ < τ →
        d2Obj mk p (fun j => zs j - if j ∈ X then toLex ((0 : ℝ), ξ) else 0) ≤
          d2Obj mk p zs -
            toLex ((0 : ℝ), ξ * ((setSum mk.s X : ℝ) - (rankMinTot mk X (p + ε • ds) : ℝ))) := by
  classical
  obtain ⟨z,hz,hX,hout⟩ := hds
  obtain rfl : z = zs := le_antisymm (hz.2 zs hzs.1) (hzs.2 z hz.1)
  obtain ⟨z',hz',_,hform⟩ := (theorem_4_3 mk p hp).2
  obtain rfl : z' = z := le_antisymm (hz'.2 z hz.1) (hz.2 z' hz'.1)
  obtain ⟨t,ht⟩ := hform Xs hXs
  have hXS : X₀ = Xs := by rw [hX]; ext j; by_cases hj : j ∈ Xs <;> simp [ht,hj]
  subst X₀
  have hd j : ds j = if j ∈ Xs then Real.exp (t j) else 0 := by simp [hout,ht]
  have hnn j : 0 ≤ ds j := by rw [hd]; split <;> positivity
  obtain ⟨a,ha,H⟩ := localCosts mk p ds hp hnn
  obtain ⟨b,hb,K⟩ := lemma_3_7 mk p ds hp hnn
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro e he he' Y _ _
  obtain ⟨τ,hτ,G⟩ := sortSlopes mk p hp Xs Y t z' ht ds hd
  refine ⟨τ,hτ,?_⟩
  intro ξ hξ hξ'
  let q := p + e • ds
  let F := fun i => polyFinset (fun S => rankMin mk i S p)
  let u := fun i => finMax (F i) (lin (fun j => lexW mk p i j - z' j))
  let v := fun i => finMax (F i) (lin (fun j => lexW mk p i j - (z' j - shift Y ξ j)))
  have each i : v i ≤ u i + infLex (ξ * (rankMin mk i Y q : ℝ)) :=
    compareBuyer mk p q hp i Y ξ e hξ.le he.le z' _ (H e he.le (he'.trans_le (min_le_left ..)) i)
      (K e he (he'.trans_le (min_le_right ..)) i) (G ξ hξ hξ' i)
  have ss : lin (fun j => z' j - shift Y ξ j) mk.s =
      lin z' mk.s - infLex (ξ * (setSum mk.s Y : ℝ)) := by
    rw [← slopeSum]
    simp only [lin,sub_eq_add_neg,zsmul_neg, zsmul_add, sum_add_distrib, sum_neg_distrib]
  have hsum := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,← map_sum,← mul_sum] at hsum
  change (∑ i, v i) + lin (fun j => z' j - shift Y ξ j) mk.s ≤
    (∑ i, u i) + lin z' mk.s - infLex (ξ * ((setSum mk.s Y : ℝ) - (rankMinTot mk Y q : ℝ)))
  rw [ss]
  apply (add_le_add hsum (le_refl _)).trans
  apply le_of_eq
  simp only [rankMinTot,Int.cast_sum,mul_sub,map_sub]
  abel
