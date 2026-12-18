-- Prove2me | solution 1 for FrictionAuction.proposition_5_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:56:30.462334+00:00
-- url     : https://prove2.me/submissions/7a677c3b-fce2-498e-ba34-9dd1c64ae955

import Theorems.hex_ed.hex_52.Thm_FrictionAuction_requirement_rank_complement
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
open FrictionAuction Finset
private def two {α : Type} (a b : α) (j : Bool) := if j then b else a
private def slopes (i : Fin 5) (j : Bool) : ℤ := ![two 1 1,two 1 1,
  two 100 100,two 5 10,two 100 400] i j
private def vals (i : Fin 5) (j : Bool) : ℤ :=
  if i = 0 ∧ j = true ∨ i = 1 ∧ j = false then 0 else slopes i j
private def valQ (i : Fin 5) (x : Bool → ℤ) : ℤ := max (if x false = 0 then 0 else vals i false)
  (if x true = 0 then 0 else vals i true)
private def valid (x : Bool → ℤ) : Prop := (0 ≤ x false ∧ x false ≤ 1) ∧ (0 ≤ x true ∧ x true ≤ 1)
private instance instValid (x : Bool → ℤ) : Decidable (valid x) := by unfold valid; infer_instance
private def bit (j : Bool) : ℤ := if j then 1 else 0
private def bits (a : Bool × Bool) := two (bit a.1) (bit a.2)
private def unitB (j k : Bool) : ℤ := if k=j then 1 else 0
private lemma boxValid (x : Bool → ℤ) : x ∈ FrictionAuction.box (fun _ => 1) ↔ valid x :=
  ⟨fun H => ⟨H false,H true⟩,fun H j => by cases j; exact H.1; exact H.2⟩
private lemma rep (x : Bool → ℤ) (h : valid x) : ∃ a, x = bits a := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨(decide (x false = 1),decide (x true = 1)),?_⟩
  funext j; cases j <;> simp [bits,two,bit] <;> split <;> omega
private lemma qpos (i : Fin 5) (j : Bool) : 0 < slopes i j := by revert i j; decide
private lemma valnn (i : Fin 5) (j : Bool) : 0 ≤ vals i j := by revert i j; decide

private def OKMove (i : Fin 5) (x y u v : Bool → ℤ) := valid u ∧ valid v ∧ valQ i x + valQ i y ≤ valQ i u + valQ i v
private instance (i : Fin 5) (x y u v : Bool → ℤ) : Decidable (OKMove i x y u v) := by unfold OKMove; infer_instance
private lemma exCheck (i : Fin 5) (a b : Bool × Bool) (j : Bool) (h : bits b j < bits a j) :
    let x := bits a
    let y := bits b
    let u := fun k => x k - unitB j k
    let v := fun k => y k + unitB j k
    OKMove i x y u v ∨ ∃ k : Bool, x k < y k ∧ OKMove i x y (fun l => u l + unitB k l) (fun l => v l - unitB k l) := by
  revert i a b j
  decide
private lemma mnat (i : Fin 5) : IsMNatConcaveOnBox (fun _ : Bool => 1) (fun x => (valQ i x : ℝ)/100) := by
  classical
  let U := fun x => if x ∈ FrictionAuction.box (fun _ : Bool => 1) then (((valQ i x : ℝ)/100 : ℝ) : WithBot ℝ) else ⊥
  have dom x : x ∈ DiscreteConvex.EconomicEquilibrium.UDom U ↔ valid x := by
    by_cases h : valid x <;> simp [DiscreteConvex.EconomicEquilibrium.UDom,U,boxValid,h]
  have val x (hx : valid x) : U x = (((valQ i x : ℝ)/100 : ℝ) : WithBot ℝ) := if_pos ((boxValid x).2 hx)
  have step x y (hx : valid x) (hy : valid y) u v (hm : OKMove i x y u v) : U x + U y ≤ U u + U v := by
    rw [val _ hx,val _ hy,val _ hm.1,val _ hm.2.1,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
    have H : (valQ i x : ℝ) + valQ i y ≤ (valQ i u : ℝ) + valQ i v := by exact_mod_cast hm.2.2
    linarith
  change DiscreteConvex.EconomicEquilibrium.MNaturalConcave U
  refine ⟨⟨0,(dom _).2 (by decide)⟩,?_⟩
  intro x hx y hy j hj
  obtain ⟨a,rfl⟩ := rep x ((dom _).1 hx)
  obtain ⟨b,rfl⟩ := rep y ((dom _).1 hy)
  rcases exCheck i a b j (mem_filter.mp hj).2 with H|⟨k,hk,H⟩
  · exact (step _ _ ((dom _).1 hx) ((dom _).1 hy) _ _ H).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    exact (step _ _ ((dom _).1 hx) ((dom _).1 hy) _ _ H).trans (Finset.le_sup (f := fun k => U (fun l => bits a l - unitB j l + unitB k l) + U (fun l => bits b l + unitB j l - unitB k l)) (s := DiscreteConvex.MConvexFunctions.SuppNeg (bits a) (bits b)) (b := k) (mem_filter.mpr ⟨mem_univ _,hk⟩))
private noncomputable def α (i : Fin 5) (j : Bool) : ℝ := (slopes i j : ℝ)/100
private noncomputable def market : Market (Fin 5) Bool where
  s _ := 1
  v i x := (valQ i x : ℝ)/100
  q i j p := α i j * p
  two_le_card := by decide
  s_nonneg _ := by decide
  v_nonneg i x hx := by
    obtain ⟨a,rfl⟩ := rep x ((boxValid _).1 hx)
    have H : ∀ (i : Fin 5) (a : Bool × Bool), 0 ≤ valQ i (bits a) := by decide
    exact div_nonneg (by exact_mod_cast H i a) (by norm_num)
  v_zero i := by simp [valQ]
  v_mono i x hx y hy h := by
    obtain ⟨a,rfl⟩ := rep x ((boxValid _).1 hx)
    obtain ⟨b,rfl⟩ := rep y ((boxValid _).1 hy)
    have m : ∀ (i : Fin 5) (a b : Bool × Bool), (∀ j, bits a j ≤ bits b j) → valQ i (bits a) ≤ valQ i (bits b) := by decide
    exact div_le_div_of_nonneg_right (by exact_mod_cast m i a b h) (by norm_num)
  v_mnat := mnat
  q_zero i j := mul_zero _
  q_cont i j := (continuous_const.mul continuous_id).continuousOn
  q_strictMono i j _ _ _ _ h := mul_lt_mul_of_pos_left h (div_pos (by exact_mod_cast qpos i j) (by norm_num))
  q_pl i j := ⟨0,fun _ => 0,fun _ => α i j,fun _ => 0,rfl,fun a b h => False.elim (by omega),fun _ _ _ _ => by ring⟩
  q_reach i j _ := by
    have ha : 0 < α i j := div_pos (by exact_mod_cast qpos i j) (by norm_num)
    have hv : 0 ≤ (valQ i (DiscreteConvex.MConvexFunctions.CharVec j) : ℝ) := by
      have H : ∀ (i : Fin 5) (j : Bool), 0 ≤ valQ i (DiscreteConvex.MConvexFunctions.CharVec j) := by decide
      exact_mod_cast H i j
    exact ⟨((valQ i (DiscreteConvex.MConvexFunctions.CharVec j) : ℝ)/100)/(α i j),div_nonneg (div_nonneg hv (by norm_num)) ha.le,by field_simp⟩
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

private noncomputable def singleVal (i : Fin 5) (j : Bool) : ℝ := (vals i j : ℝ)/100
private noncomputable def bidU (i : Fin 5) (p : Bool → ℝ) (j : Bool) := singleVal i j - α i j * p j
private noncomputable def pick (i : Fin 5) (p : Bool → ℝ) : Finset Bool :=
  univ.filter fun j => bidU i p (!j) ≤ bidU i p j
private def price (a b : ℝ) := two (1-a) (1-b)
private lemma repFour (x : Bool → ℤ) (hx : valid x) :
    x = 0 ∨ x = unitB false ∨ x = unitB true ∨ x = (fun _ => 1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := rep x hx
  cases a <;> cases b <;> decide
private lemma validUnit (j : Bool) : valid (unitB j) := by cases j <;> decide
private lemma valUnit (i : Fin 5) (j : Bool) : valQ i (unitB j) = vals i j := by revert i j; decide
private lemma valFull (i : Fin 5) : valQ i (fun _ => 1) = max (vals i false) (vals i true) := by simp [valQ]
private lemma uUnit (i : Fin 5) (p : Bool → ℝ) (j : Bool) : utility market i (unitB j) p = bidU i p j := by
  change (valQ i (unitB j) : ℝ)/100 - (∑ k, α i k * p k * (unitB j k : ℝ)) = _
  rw [valUnit]
  simp [bidU,singleVal,unitB,mul_ite]
private lemma uZero (i : Fin 5) (p : Bool → ℝ) : utility market i 0 p = 0 := by
  change (valQ i 0 : ℝ)/100 - _ = 0
  simp [valQ]
private lemma uBound (i : Fin 5) (p : Bool → ℝ) (hp : 0 ≤ p) (H : 0 < max (bidU i p false) (bidU i p true))
    (x : Bool → ℤ) (hx : valid x) : utility market i x p ≤ max (bidU i p false) (bidU i p true) := by
  rcases repFour x hx with rfl|rfl|rfl|rfl
  · rw [uZero]; exact H.le
  · rw [uUnit]; exact le_max_left ..
  · rw [uUnit]; exact le_max_right ..
  · change (valQ i (fun _ => 1) : ℝ)/100 - _ ≤ _
    rw [valFull,Fintype.sum_bool]
    change (↑(max (vals i false) (vals i true)) : ℝ)/100 - (α i true * p true * (1:ℤ) + α i false * p false * (1:ℤ)) ≤ _
    have nn j : 0 ≤ α i j * p j := mul_nonneg (div_nonneg (by exact_mod_cast (qpos i j).le) (by norm_num)) (hp j)
    rcases le_total (vals i false) (vals i true) with h|h
    · rw [max_eq_right h]; apply le_trans _ (le_max_right ..); dsimp [bidU,singleVal]; push_cast; linarith [nn false]
    · rw [max_eq_left h]; apply le_trans _ (le_max_left ..); dsimp [bidU,singleVal]; push_cast; linarith [nn true]

private lemma unitMin (i : Fin 5) (p : Bool → ℝ) (hp : 0 ≤ p)
    (H : 0 < max (bidU i p false) (bidU i p true)) (x : Bool → ℤ) :
    x ∈ minDemand market i p ↔ ∃ j ∈ pick i p, x = unitB j := by
  have matchU (j : Bool) : j ∈ pick i p ↔ max (bidU i p false) (bidU i p true) = bidU i p j := by
    cases j <;> simp [pick]
  have hit : ∃ j ∈ pick i p, max (bidU i p false) (bidU i p true) = bidU i p j := by
    rcases le_total (bidU i p false) (bidU i p true) with h|h
    · exact ⟨true,(matchU _).2 (max_eq_right h),max_eq_right h⟩
    · exact ⟨false,(matchU _).2 (max_eq_left h),max_eq_left h⟩
  have D (j : Bool) : unitB j ∈ demand market i p ↔ j ∈ pick i p := by
    obtain ⟨k,hk,eq⟩ := hit
    constructor
    · intro hh
      apply (matchU _).2
      apply le_antisymm _ (by cases j; exact le_max_left ..; exact le_max_right ..)
      rw [eq,← uUnit,← uUnit]; exact hh.2 _ ((boxValid _).2 (validUnit k))
    · intro hj
      refine ⟨(boxValid _).2 (validUnit j),fun y hy => ?_⟩
      rw [uUnit,← (matchU _).1 hj]
      exact uBound i p hp H y ((boxValid _).1 hy)
  have nzero : (0 : Bool → ℤ) ∉ demand market i p := by
    intro hz
    obtain ⟨k,hk,eq⟩ := hit
    have h := hz.2 (unitB k) ((boxValid _).2 (validUnit k))
    rw [uUnit,uZero,← eq] at h; linarith
  constructor
  · intro hx
    rcases repFour x ((boxValid _).1 hx.1.1) with rfl|rfl|rfl|rfl
    · exact (nzero hx.1).elim
    · exact ⟨false,(D _).1 hx.1,rfl⟩
    · exact ⟨true,(D _).1 hx.1,rfl⟩
    · obtain ⟨k,hk,_⟩ := hit
      have he := hx.2 _ ((D _).2 hk) (fun j => by change (if j = k then (1:ℤ) else 0) ≤ 1; split <;> norm_num)
      have := congrFun he (!k)
      cases k <;> norm_num [unitB] at this
  · rintro ⟨j,hj,rfl⟩
    refine ⟨(D _).2 hj,fun y hy yle => ?_⟩
    rcases repFour y ((boxValid _).1 hy.1) with rfl|rfl|rfl|rfl
    · exact (nzero hy).elim
    · cases j <;> first | rfl | exact False.elim (by have := yle false; norm_num [unitB] at this)
    · cases j <;> first | rfl | exact False.elim (by have := yle true; norm_num [unitB] at this)
    · have h := yle (!j); cases j <;> norm_num [unitB] at h

private lemma rankU (i : Fin 5) (p : Bool → ℝ) (hp : 0 ≤ p) (H : 0 < max (bidU i p false) (bidU i p true))
    (S : Finset Bool) : rankMin market i S p = if ∃ j ∈ pick i p, j ∈ S then 1 else 0 := by
  classical
  let T := pick i p
  have sumU j : setSum (unitB j) S = if j ∈ S then (1:ℤ) else 0 := by simp [unitB,setSum]
  obtain ⟨x,hx,eq⟩ := (minSpec market p i S).1
  obtain ⟨j,hj,rfl⟩ := (unitMin i p hp H x).1 hx
  by_cases h : ∃ j ∈ pick i p, j ∈ S
  · rw [if_pos h]
    obtain ⟨k,hk,hs⟩ := h
    apply le_antisymm (by rw [eq,sumU]; split <;> decide)
    have K := (minSpec market p i S).2 (unitB k) ((unitMin i p hp H _).2 ⟨k,hk,rfl⟩)
    simpa [sumU,hs] using K
  · simp [h,eq,sumU,show j ∉ S from fun h' => h ⟨j,hj,h'⟩]
open FrictionAuction Finset
private lemma polyMem {M : Type} [Fintype M] [DecidableEq M] (R : Finset M → ℤ) (x : M → ℤ) :
    x ∈ polyFinset R ↔ x ∈ polymatroid R := by
  classical
  simp only [polyFinset,mem_filter,and_iff_right_iff_imp]
  intro h
  simp only [Fintype.mem_piFinset,mem_Icc]
  exact fun j => ⟨h.1 j,by simpa [setSum] using h.2 {j}⟩
private noncomputable def bids (a b : ℝ) (i : Fin 5) := ![two (a/100) ((b-1)/100),two ((a-1)/100) (b/100),
  two a b,two (a/20) (b/10),two a (4*b)] i
private lemma bids_eq (a b : ℝ) (i : Fin 5) (j : Bool) : bidU i (price a b) j = bids a b i j := by
  fin_cases i <;> cases j <;> norm_num [bidU,singleVal,α,slopes,vals,bids,price,two] <;> ring
private lemma priceNN (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) : 0 ≤ price a b := by
  intro j; cases j <;> simp [price,two,sub_nonneg,ha,hb]
private lemma bidsPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i : Fin 5) :
    0 < max (bidU i (price a b) false) (bidU i (price a b) true) := by
  rw [bids_eq,bids_eq,lt_max_iff]
  fin_cases i <;> norm_num [bids,two] <;> first | positivity | left; positivity | right; positivity | linarith
private lemma pickNonempty (i : Fin 5) (p : Bool → ℝ) : (pick i p).Nonempty := by
  rcases le_total (bidU i p false) (bidU i p true) with h|h
  · exact ⟨true,by simpa [pick] using h⟩
  · exact ⟨false,by simpa [pick] using h⟩
private lemma reqSpec2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) (i : Fin 5) :
    req market i univ (price a b) = 1 ∧ req market i ∅ (price a b) = 0 ∧
      ∀ j, req market i {j} (price a b) = if bids a b i (!j) < bids a b i j then 1 else 0 := by
  classical
  let p := price a b
  have H := rankU i p (priceNN a b ha' hb') (bidsPos a b ha hb i)
  have root : rankMin market i univ p = 1 := by
    obtain ⟨j,hj⟩ := pickNonempty i p
    rw [H,if_pos ⟨j,hj,mem_univ _⟩]
  have reqE S := requirement_rank_complement market p (priceNN _ _ ha' hb') i S
  change req market i univ p = 1 ∧ req market i ∅ p = 0 ∧ _
  refine ⟨by rw [reqE,root]; simp [H],by rw [reqE]; simp,fun j => ?_⟩
  have comp : univ \ {j} = {(!j)} := by ext k; cases j <;> cases k <;> decide
  change req market i {j} p = _
  rw [reqE,comp,root,H]
  cases j <;> simp [pick,p,bids_eq] <;> split <;> simp_all
private lemma sets2 (S : Finset Bool) : S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = univ := by
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · right; right; right; ext j; cases j <;> simp [hf,ht]
  · right; left; ext j; cases j <;> simp [hf,ht]
  · right; right; left; ext j; cases j <;> simp [hf,ht]
  · left; ext j; cases j <;> simp [hf,ht]
private lemma region (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    IsMinMaxOverDemanded market (price a b) univ ↔ b ≤ a ∧ a ≤ 4*b := by
  let p := price a b
  let O := fun S => overDemand market S p
  have R := reqSpec2 a b ha hb ha' hb'
  have full : O univ = 3 := by
    change (∑ i, req market i univ (price a b)) - (∑ j : Bool, (1:ℤ)) = 3
    simp_rw [fun i => (R i).1]
    norm_num [Fintype.sum_bool]
  have empty : O ∅ = 0 := by simp [O,overDemand,p,fun i => (R i).2.1,setSum]
  have sep (j : Bool) : O {j} = (∑ i : Fin 5, if bids a b i (!j) < bids a b i j then 1 else 0) - 1 := by
    simp only [O,overDemand,p,fun i => (R i).2.2 j,setSum,sum_singleton]; rfl
  have criterion : IsMinMaxOverDemanded market p univ ↔ O {false} < 3 ∧ O {true} < 3 := by
    constructor
    · intro H
      have lt3 j : O {j} < 3 := by
        apply lt_of_le_of_ne ((H.1 _).trans_eq full)
        intro eq
        have h := H.2 {j} (fun S => (H.1 S).trans_eq (full.trans eq.symm))
        have nh := h (mem_univ (!j)); cases j <;> simp at nh
      exact ⟨lt3 _,lt3 _⟩
    · rintro ⟨hf,ht⟩
      constructor
      · intro S; change O S ≤ O univ
        rcases sets2 S with rfl|rfl|rfl|rfl <;> omega
      · intro S h
        have h' : O univ ≤ O S := h univ
        rcases sets2 S with rfl|rfl|rfl|rfl <;> first | omega | exact Subset.rfl
  rw [criterion,sep,sep]
  have h0 : ¬ a/100 < (b-1)/100 := by linarith
  have h1 : (b-1)/100 < a/100 := by linarith
  have h2 : ¬ b/100 < (a-1)/100 := by linarith
  have h3 : (a-1)/100 < b/100 := by linarith
  simp only [Fin.sum_univ_five]
  change (((if (b-1)/100 < a/100 then (1:ℤ) else 0) + (if b/100 < (a-1)/100 then 1 else 0) +
      (if b < a then 1 else 0) + (if b/10 < a/20 then 1 else 0) + (if 4*b < a then 1 else 0)) - 1 < 3 ∧
      ((if a/100 < (b-1)/100 then (1:ℤ) else 0) + (if (a-1)/100 < b/100 then 1 else 0) +
      (if a < b then 1 else 0) + (if a/20 < b/10 then 1 else 0) + (if a < 4*b then 1 else 0)) - 1 < 3) ↔ _
  simp only [if_pos h1,if_neg h2,if_neg h0,if_pos h3]
  by_cases hlo : a < b
  · simp [hlo,not_le.mpr hlo,show a/20 < b/10 by linarith,show a < 4*b by linarith]
  · by_cases hhi : 4*b < a
    · simp [hhi,not_le.mpr hhi,show b/10 < a/20 by linarith,show b < a by linarith]
    · simp only [if_neg hlo,if_neg hhi,not_lt.mp hlo,not_lt.mp hhi,and_self,iff_true]
      constructor <;> split_ifs <;> norm_num
private lemma unitPoly (i : Fin 5) (p : Bool → ℝ) (hp : 0 ≤ p)
    (H : 0 < max (bidU i p false) (bidU i p true)) (x : Bool → ℤ) :
    x ∈ polyFinset (fun S => rankMin market i S p) ↔ x = 0 ∨ ∃ j ∈ pick i p, x = unitB j := by
  have R := rankU i p hp H
  have rk1 S : rankMin market i S p ≤ 1 := by rw [R]; split <;> norm_num
  have sumU j S : setSum (unitB j) S = if j ∈ S then (1:ℤ) else 0 := by simp [unitB,setSum]
  rw [polyMem]
  constructor
  · intro hx
    have bv : valid x := ⟨⟨hx.1 _,(by simpa [setSum] using (hx.2 {false}).trans (rk1 _))⟩,
      hx.1 _,by simpa [setSum] using (hx.2 {true}).trans (rk1 _)⟩
    rcases repFour x bv with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · right; refine ⟨false,?_,rfl⟩; by_contra h
      have hh := hx.2 {false}; simp [R,sumU,h] at hh
    · right; refine ⟨true,?_,rfl⟩; by_contra h
      have hh := hx.2 {true}; simp [R,sumU,h] at hh
    · have hh := (hx.2 univ).trans (rk1 _); norm_num [setSum,Fintype.sum_bool] at hh
  · rintro (rfl|⟨j,hj,rfl⟩)
    · refine ⟨fun _ => le_rfl,fun S => ?_⟩; dsimp only; rw [R]; simp only [setSum,Pi.zero_apply,sum_const_zero]; split <;> norm_num
    · refine ⟨fun k => by simp [unitB]; split <;> norm_num,fun S => ?_⟩
      dsimp only; rw [R,sumU]; by_cases h : j ∈ S
      · rw [if_pos h,if_pos ⟨j,hj,h⟩]
      · rw [if_neg h]; split <;> norm_num

private noncomputable def reward (p : Bool → ℝ) (z : Bool → ℝ ×ₗ ℝ) (i : Fin 5) :=
  finMax (polyFinset (fun S => rankMin market i S p)) (fun x => ∑ j, (x j) • (lexW market p i j - z j))
private lemma cash (p : Bool → ℝ) (z : Bool → ℝ ×ₗ ℝ) :
    d2Obj market p z = reward p z 0 + reward p z 1 + reward p z 2 + reward p z 3 + reward p z 4 +
      z false + z true := by
  change (∑ i, reward p z i) + (∑ j, (1:ℤ) • z j) = _
  rw [Fin.sum_univ_five,Fintype.sum_bool]; simp only [one_zsmul]; abel

private lemma rewardSpec (i : Fin 5) (p : Bool → ℝ) (hp : 0 ≤ p)
    (H : 0 < max (bidU i p false) (bidU i p true)) (z : Bool → ℝ ×ₗ ℝ) :
    0 ≤ reward p z i ∧ (∀ j ∈ pick i p, lexW market p i j - z j ≤ reward p z i) ∧
      ∀ c, 0 ≤ c → (∀ j ∈ pick i p, lexW market p i j - z j ≤ c) → reward p z i ≤ c := by
  let F := polyFinset (fun S => rankMin market i S p)
  let f := fun x : Bool → ℤ => ∑ j, x j • (lexW market p i j - z j)
  have memF := unitPoly i p hp H
  have hzero : (0 : Bool → ℤ) ∈ F := (memF _).2 (Or.inl rfl)
  have hn : F.Nonempty := ⟨_,hzero⟩
  have eq : reward p z i = F.sup' hn f := dif_pos hn
  have zero : f 0 = 0 := by simp [f]
  have u j : f (unitB j) = lexW market p i j - z j := by cases j <;> simp [f,unitB,Fintype.sum_bool]
  rw [eq]
  refine ⟨zero ▸ F.le_sup' f hzero,fun j hj => ?_,fun c hc H => ?_⟩
  · rw [← u]; exact F.le_sup' f ((memF _).2 (Or.inr ⟨j,hj,rfl⟩))
  · apply Finset.sup'_le; intro x hx
    rcases (memF _).1 hx with rfl|⟨j,hj,rfl⟩
    · simpa only [zero] using hc
    · simpa only [u] using H j hj

private lemma dualCert2 (p : Bool → ℝ) (hp : 0 ≤ p) (H : ∀ i, 0 < max (bidU i p false) (bidU i p true))
    (z : Bool → ℝ ×ₗ ℝ) (hn : 0 ≤ z) (hd0 : pick 0 p = {false}) (hd1 : pick 1 p = {true})
    (high0 : z false ≤ lexW market p 0 false) (high1 : z true ≤ lexW market p 1 true)
    (low : ∀ (i : Fin 5), 2 ≤ i.val → ∀ j ∈ pick i p, lexW market p i j ≤ z j)
    (hit : ∀ j, ∃ i : Fin 5, 2 ≤ i.val ∧ j ∈ pick i p ∧ lexW market p i j = z j) :
    IsD2MinimalSol market p z := by
  let W := lexW market p
  let K := W 0 false + W 1 true
  have S q i := rewardSpec i p hp (H i) q
  have d0 q := (S q 0).2.1 false (by simp [hd0])
  have d1 q := (S q 1).2.1 true (by simp [hd1])
  have eq0 : reward p z 0 = W 0 false - z false := by
    apply le_antisymm ((S _ _).2.2 _ (sub_nonneg.mpr high0) ?_) (d0 _)
    intro j hj; have he := Finset.mem_singleton.mp (hd0 ▸ hj); subst j; exact le_rfl
  have eq1 : reward p z 1 = W 1 true - z true := by
    apply le_antisymm ((S _ _).2.2 _ (sub_nonneg.mpr high1) ?_) (d1 _)
    intro j hj; have he := Finset.mem_singleton.mp (hd1 ▸ hj); subst j; exact le_rfl
  have zero (i : Fin 5) (hi : 2 ≤ i.val) : reward p z i = 0 :=
    le_antisymm ((S _ _).2.2 _ le_rfl (fun j hj => sub_nonpos.mpr (low i hi j hj))) (S _ _).1
  have eq : d2Obj market p z = K := by rw [cash,eq0,eq1,zero 2 (by decide),zero 3 (by decide),zero 4 (by decide)]; dsimp [K]; abel
  have LB q : K + reward p q 2 + reward p q 3 + reward p q 4 ≤ d2Obj market p q := by
    rw [cash]
    have A := d0 q; have B := d1 q
    change W 0 false - q false ≤ _ at A
    change W 1 true - q true ≤ _ at B
    dsimp only [K]
    grind
  refine ⟨⟨hn,fun q _ => ?_⟩,fun q hq j => ?_⟩
  · rw [eq]
    exact (by have h2 := (S q 2).1; have h3 := (S q 3).1; have h4 := (S q 4).1
              exact le_trans (by grind) (LB q))
  · have above := hq.2 z hn
    rw [eq] at above
    have hsum := (LB q).trans above
    obtain ⟨i,hi,hj,he⟩ := hit j
    have h := (S q i).2.1 j hj
    rw [he] at h
    have n2 := (S q 2).1; have n3 := (S q 3).1; have n4 := (S q 4).1
    fin_cases i <;> norm_num at hi <;> grind

private def available (upper : Bool) (i : Fin 5) : Finset Bool :=
  ![{false},{true},if upper then {false} else univ,if upper then {false} else {true},
      if upper then univ else {true}] i
private lemma pickTable (u : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (eq : a = if u then 4*b else b) (i : Fin 5) : pick i (price a b) = available u i := by
  ext j
  simp only [pick,mem_filter,mem_univ,true_and,bids_eq]
  cases u <;> norm_num at eq <;> fin_cases i <;> cases j <;> norm_num [available,bids,two] <;> linarith
private noncomputable def β (v : ℝ) : ℝ ×ₗ ℝ := toLex ((1:ℝ),Real.log v)
private lemma betaLe (a b : ℝ) (ha : 0 < a) (h : a ≤ b) : β a ≤ β b :=
  Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,Real.strictMonoOn_log.monotoneOn ha (ha.trans_le h) h⟩)
private lemma weight (p : Bool → ℝ) (i : Fin 5) (j : Bool) : lexW market p i j = β (1/α i j) := by
  have h : HasDerivAt (market.q i j) (α i j) (p j) := by
    change HasDerivAt (fun t => α i j * t) _ _
    simpa using (hasDerivAt_id (p j)).const_mul (α i j)
  have hh := h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (p j))
  simp [lexW,rderiv,hh,β,one_div]
private noncomputable def direction (u : Bool) := if u then two (20:ℝ) (1/4) else two 1 10
private lemma dirpos (u j : Bool) : 0 < direction u j := by cases u <;> cases j <;> norm_num [direction,two]
private lemma actualOutput (u : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (eq : a = if u then 4*b else b) :
    IsAlg2Output market (price a b) univ (direction u) := by
  let p := price a b
  let z := fun j => β (direction u j)
  have tab := pickTable u a b ha hb ha' hb' eq
  have isc : IsD2MinimalSol market p z := by
    apply dualCert2 p (priceNN _ _ ha' hb') (bidsPos a b ha hb) z
    · intro j; exact Prod.Lex.le_iff.mpr (Or.inl (by norm_num [z,β]))
    · exact (tab 0).trans (by cases u <;> decide)
    · exact (tab 1).trans (by cases u <;> decide)
    · rw [weight]; apply betaLe _ _ (dirpos ..); cases u <;> norm_num [α,slopes,direction,two]
    · rw [weight]; apply betaLe _ _ (dirpos ..); cases u <;> norm_num [α,slopes,direction,two]
    · intro i hi j hj
      rw [tab] at hj
      rw [weight]; apply betaLe
      · exact one_div_pos.mpr (div_pos (by exact_mod_cast qpos i j) (by norm_num))
      · cases u <;> fin_cases i <;> cases j <;> norm_num [available,direction,α,slopes,two] at *
    · intro j
      cases u <;> cases j
      · refine ⟨2,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((100:ℝ)/100)) = β 1; norm_num
      · refine ⟨3,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((10:ℝ)/100)) = β 10; norm_num
      · refine ⟨3,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((5:ℝ)/100)) = β 20; norm_num
      · refine ⟨4,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((400:ℝ)/100)) = β (1/4); norm_num
  exact ⟨z,isc,by simp [z,β],fun j => by simp [z,β,Real.exp_log (dirpos u j)]⟩
private lemma output2 (u : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (eq : a = if u then 4*b else b) (X : Finset Bool) (d : Bool → ℝ) (ho : IsAlg2Output market (price a b) X d) :
    X = univ ∧ d = direction u := by
  let p := price a b
  let z := fun j => β (direction u j)
  have tab := pickTable u a b ha hb ha' hb' eq
  have isc : IsD2MinimalSol market p z := by
    apply dualCert2 p (priceNN _ _ ha' hb') (bidsPos a b ha hb) z
    · intro j; exact Prod.Lex.le_iff.mpr (Or.inl (by norm_num [z,β]))
    · exact (tab 0).trans (by cases u <;> decide)
    · exact (tab 1).trans (by cases u <;> decide)
    · rw [weight]; apply betaLe _ _ (dirpos ..); cases u <;> norm_num [α,slopes,direction,two]
    · rw [weight]; apply betaLe _ _ (dirpos ..); cases u <;> norm_num [α,slopes,direction,two]
    · intro i hi j hj
      rw [tab] at hj
      rw [weight]; apply betaLe
      · exact one_div_pos.mpr (div_pos (by exact_mod_cast qpos i j) (by norm_num))
      · cases u <;> fin_cases i <;> cases j <;> norm_num [available,direction,α,slopes,two] at *
    · intro j
      cases u <;> cases j
      · refine ⟨2,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((100:ℝ)/100)) = β 1; norm_num
      · refine ⟨3,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((10:ℝ)/100)) = β 10; norm_num
      · refine ⟨3,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((5:ℝ)/100)) = β 20; norm_num
      · refine ⟨4,by decide,?_,?_⟩
        · rw [tab]; decide
        · rw [weight]; change β (1 / ((400:ℝ)/100)) = β (1/4); norm_num
  obtain ⟨z',hz',hX,hD⟩ := ho
  obtain rfl : z' = z := le_antisymm (hz'.2 z isc.1) (isc.2 z' hz'.1)
  have XX : X = univ := by rw [hX]; simp [z,β]
  refine ⟨XX,funext fun j => ?_⟩
  rw [hD,XX,if_pos (mem_univ _)]
  exact Real.exp_log (dirpos ..)
private lemma path (u : Bool) (a b t : ℝ) : price a b + t • direction u =
    price (a - t * direction u false) (b - t * direction u true) := by
  funext j; cases j <;> simp [price,two] <;> ring
private lemma support (u : Bool) : posSupp (direction u) = univ := by
  ext j; simp [posSupp,dirpos]
private noncomputable def cap (u : Bool) (b : ℝ) := if u then 12*b/79 else b/13
private lemma capSpec (u : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (eq : a = if u then 4*b else b) : IsGreatest (stepSet market (price a b) (direction u)) (cap u b) := by
  have ratio t (ht : 0 ≤ t) (h1 : 0 < a-t*direction u false) (h2 : 0 < b-t*direction u true) :
      IsMinMaxOverDemanded market (price a b + t • direction u) (posSupp (direction u)) ↔
        b-t*direction u true ≤ a-t*direction u false ∧ a-t*direction u false ≤ 4*(b-t*direction u true) := by
    rw [path,support]
    exact region _ _ h1 h2 ((sub_le_self _ (mul_nonneg ht (dirpos ..).le)).trans ha')
      ((sub_le_self _ (mul_nonneg ht (dirpos ..).le)).trans hb')
  constructor
  · constructor
    · cases u <;> simp [cap] <;> positivity
    · intro t ht htc
      apply (ratio t ht ?_ ?_).2
      all_goals cases u <;> norm_num [direction,two,cap] at * <;> first | constructor <;> linarith | linarith
  · intro c h
    by_contra! hc
    let B := if u then b/5 else b/10
    have hB : cap u b < B := by cases u <;> simp [cap,B] <;> linarith
    obtain ⟨t,ht,hmin⟩ := exists_between (lt_min hc hB)
    have htc := hmin.trans_le (min_le_left ..)
    have htb := hmin.trans_le (min_le_right ..)
    have hn : 0 ≤ t := by cases u <;> simp [cap] at ht <;> linarith
    have H := (ratio t hn (by cases u <;> norm_num [B,cap,direction,two] at * <;> linarith)
      (by cases u <;> norm_num [B,cap,direction,two] at * <;> linarith)).1 (h.2 t hn htc)
    cases u <;> norm_num [cap,direction,two] at * <;> obtain ⟨_,_⟩ := H <;> linarith

private def boundary (p : Bool → ℝ) : Prop :=
  ∃ (u : Bool) (a b : ℝ), 0 < a ∧ 0 < b ∧ a ≤ 1 ∧ b ≤ 1 ∧ (a = if u then 4*b else b) ∧ p = price a b
private lemma startB : boundary 0 :=
  ⟨false,1,1,by norm_num,by norm_num,le_rfl,le_rfl,rfl,by ext j; cases j <;> simp [price,two]⟩
private lemma activeB (p : Bool → ℝ) (h : boundary p) : IsMinMaxOverDemanded market p univ := by
  obtain ⟨u,a,b,ha,hb,ha',hb',eq,rfl⟩ := h
  apply (region _ _ ha hb ha' hb').2
  cases u <;> norm_num at eq <;> constructor <;> linarith
private lemma nextB (p d p' : Bool → ℝ) (h : boundary p) (hi : IsIteration market p d p')
    (ho : IsAlg2Output market p (posSupp d) d) : boundary p' := by
  obtain ⟨u,a,b,ha,hb,ha',hb',eq,rfl⟩ := h
  obtain ⟨_,rfl⟩ := output2 u a b ha hb ha' hb' eq _ d ho
  obtain ⟨c,hc,rfl⟩ := hi.2.2
  obtain rfl : c = cap u b := hc.unique (capSpec u a b ha hb ha' hb' eq).isLUB
  rw [path]
  refine ⟨!u,_,_,?_,?_,?_,?_,?_,rfl⟩
  all_goals cases u <;> norm_num [cap,direction,two] at * <;> linarith
private lemma stepExists (p : Bool → ℝ) (hp : boundary p) :
    ∃ (d p' : Bool → ℝ), IsIteration market p d p' ∧ IsAlg2Output market p (posSupp d) d ∧
       boundary p' ∧ IsMinMaxOverDemanded market p' (posSupp d) := by
  obtain ⟨u,a,b,ha,hb,ha',hb',eq,rfl⟩ := hp
  let d := direction u
  let c := cap u b
  have calcStep := capSpec u a b ha hb ha' hb' eq
  have hpos : 0 < c := by cases u <;> simp [c,cap] <;> positivity
  have output : IsAlg2Output market (price a b) (posSupp d) d := by
    rw [show posSupp d = univ from support u]
    exact actualOutput u a b ha hb ha' hb' eq
  have iter : IsIteration market (price a b) d (price a b + c • d) := by
    refine ⟨⟨fun j => (dirpos u j).le,c,hpos,calcStep.1.2⟩,?_,c,calcStep.isLUB,rfl⟩
    rw [show posSupp d = univ from support u]; exact univ_nonempty
  have hnext := nextB _ _ _ ⟨u,a,b,ha,hb,ha',hb',eq,rfl⟩ iter output
  exact ⟨d,_,iter,output,hnext,by rw [show posSupp d = univ from support u]; exact activeB _ hnext⟩
theorem solution : ¬ (∀ {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M),
    (∀ (T : ℕ) (P D : ℕ → M → ℝ), IsPartialRun mk T P D →
      (∀ t < T, IsAlg2Output mk (P t) (posSupp (D t)) (D t)) →
      ∀ t < T, ¬ EndsWithEventA mk P D t →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          (∃ (i : N) (j : M),
              rderiv (mk.q i j) ((P (t + 1) - ε • D t) j) ≠ rderiv (mk.q i j) (P (t + 1) j)) ∨
          overDemand mk (posSupp (D t)) (P (t + 1)) <
              overDemand mk (posSupp (D t)) (P (t + 1) - ε • D t) ∨
          (∃ zt z : M → ℝ ×ₗ ℝ, IsD2Minimizer mk (P (t + 1) - ε • D t) zt ∧
              IsD2Minimizer mk (P (t + 1)) z ∧
              d2Obj mk (P (t + 1) - ε • D t) zt < d2Obj mk (P (t + 1)) z) ∨
          (∃ zt z : M → ℝ ×ₗ ℝ, IsD2MinimalSol mk (P (t + 1) - ε • D t) zt ∧
              IsD2MinimalSol mk (P (t + 1)) z ∧
              d2Obj mk (P (t + 1) - ε • D t) zt = d2Obj mk (P (t + 1)) z ∧ zt ≤ z ∧ zt ≠ z)) ∧
    ¬ ∃ (P D : ℕ → M → ℝ) (t₀ : ℕ), (∀ T : ℕ, IsPartialRun mk T P D) ∧
        (∀ t : ℕ, IsAlg2Output mk (P t) (posSupp (D t)) (D t)) ∧
        ∀ t : ℕ, t₀ ≤ t → ¬ EndsWithEventA mk P D t) := by
  classical
  intro h
  apply (h market).2
  let B := {p : Bool → ℝ // boundary p}
  choose vel endp it out hb ev using fun q : B => stepExists q.val q.property
  let nxt := fun q : B => (⟨endp q,hb q⟩ : B)
  let pathB (t : ℕ) := (nxt^[t]) (⟨0,startB⟩ : B)
  have stepEq (t : ℕ) : pathB (t+1) = nxt (pathB t) := Function.iterate_succ_apply' .. 
  refine ⟨fun t => (pathB t).val,fun t => vel (pathB t),0,fun T => ⟨rfl,?_⟩,fun t => out (pathB t),?_⟩
  · intro t _
    change IsIteration market (pathB t).val (vel (pathB t)) (pathB (t+1)).val
    rw [stepEq]; exact it (pathB t)
  · intro t _ hn
    apply hn
    change IsMinMaxOverDemanded market (pathB (t+1)).val (posSupp (vel (pathB t)))
    rw [stepEq]; exact ev (pathB t)
