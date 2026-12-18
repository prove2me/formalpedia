-- Prove2me | solution 1 for SubmodGAPRandOrder.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:58:09.355392+00:00
-- url     : https://prove2.me/submissions/77b4a272-5399-4310-8759-27ed1fd5a83c

import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open SubmodGAPRandOrder Finset
private abbrev NMS {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) :=
  ForestRoundingNSW.Rounding.IsNMS f

private lemma marg_anti {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : NMS f) (U S T : Finset E) (hst : S ⊆ T) :
    setMarginal f U T ≤ setMarginal f U S := by
  have h := hf.2.2 (U ∪ S) T
  rw [union_assoc,union_eq_right.mpr hst] at h
  have hm := hf.2.1 S ((U ∪ S) ∩ T) (fun e he => mem_inter.mpr ⟨mem_union_right _ he,hst he⟩)
  unfold setMarginal
  linarith

private lemma set_upper {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : NMS f) (Y S : Finset E) :
    f S ≤ f Y + ∑ e ∈ S, setMarginal f {e} Y := by
  apply (hf.2.1 S (S ∪ Y) subset_union_left).trans
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [insert_union,sum_insert ha]
    have h := marg_anti hf {a} Y (S ∪ Y) subset_union_right
    simp only [setMarginal,singleton_union] at h ih ⊢
    linarith

private noncomputable def bits {E : Type} [Fintype E] [DecidableEq E] : Finset E ≃ (E → Bool) where
  toFun S e := decide (e ∈ S)
  invFun b := univ.filter (fun e => b e = true)
  left_inv S := by ext e;simp
  right_inv b := by ext e;simp

private noncomputable def wt {E : Type} [Fintype E] [DecidableEq E] (x : E → ℝ) (S : Finset E) :=
  ∏ e, if e ∈ S then x e else 1 - x e

private lemma prod_bits {E : Type} [Fintype E] [DecidableEq E] (u v : E → ℝ) :
    (∑ S : Finset E, ∏ e, if e ∈ S then u e else v e) = ∏ e, (u e + v e) := by
  classical
  rw [←Equiv.sum_comp (bits (E:=E)).symm]
  change (∑ b : E → Bool, ∏ e, if e ∈ univ.filter (fun i => b i = true) then u e else v e) = _
  simp only [mem_filter,mem_univ,true_and]
  rw [←Fintype.prod_sum (fun (e : E) (b : Bool) => if b then u e else v e)]
  simp

private lemma wt_sum {E : Type} [Fintype E] [DecidableEq E] (x : E → ℝ) :
    ∑ S, wt x S = 1 := by
  unfold wt
  rw [prod_bits]
  simp

private lemma wt_marg {E : Type} [Fintype E] [DecidableEq E] (x : E → ℝ) (i : E) :
    (∑ S, if i ∈ S then wt x S else 0) = x i := by
  classical
  let v (e : E) := if e=i then 0 else 1-x e
  have h (S : Finset E) : (if i ∈ S then wt x S else 0) = ∏ e, if e ∈ S then x e else v e := by
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      apply prod_congr rfl
      intro e _
      by_cases he : e=i
      · subst e;simp [hi]
      · simp [v,he]
    · rw [if_neg hi]
      exact (prod_eq_zero (mem_univ i) (by simp [hi,v])).symm
  simp_rw [h]
  rw [prod_bits]
  have E' e : x e + v e = if e=i then x e else 1 := by by_cases h : e=i <;> simp [v,h]
  simp [E',Fintype.prod_ite_eq']

private lemma frac_upper {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : NMS f) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (Y : Finset E) :
    NonmonotoneSubmod.Shared.F f x ≤ f Y + ∑ e, x e * setMarginal f {e} Y := by
  classical
  change (∑ S, f S * wt x S) ≤ _
  have nn S : 0 ≤ wt x S := prod_nonneg fun e _ => by split <;> linarith [(hx e).1,(hx e).2]
  have h := sum_le_sum (fun S (_ : S ∈ univ) => mul_le_mul_of_nonneg_right (set_upper hf Y S) (nn S))
  apply h.trans_eq
  simp_rw [add_mul,sum_add_distrib,←mul_sum,wt_sum,mul_one]
  congr 1
  have term (S : Finset E) : (∑ e ∈ S, setMarginal f {e} Y) * wt x S =
      ∑ e, (if e∈S then wt x S else 0) * setMarginal f {e} Y := by
    simp only [ite_mul,zero_mul,←sum_filter,show univ.filter (fun e => e ∈ S) = S by ext;simp]
    rw [sum_mul];apply sum_congr rfl;intro;intro;ring
  simp_rw [term]
  rw [sum_comm]
  simp_rw [←sum_mul,wt_marg]

private abbrev Point (n p : ℕ) := Fin n × Fin p → ℝ
private noncomputable def choice {n p : ℕ} (μ : PMF (Point n p)) (i : Fin n) :=
  μ.bind (fun x => selectOpt (fun v => x (i,v)))

private lemma approx_marg {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ) (hf : NMS f)
    (μ : PMF (Point n p)) (Q : Finset (Fin n)) (Y : Finset (Fin n × Fin p))
    (hn : ∀ x ∈ μ.support, ∀ e, 0 ≤ x e)
    (hz : ∀ x ∈ μ.support, ∀ e : Fin n × Fin p, e.1 ∉ Q → x e = 0)
    (hr : ∀ x ∈ μ.support, ∀ i, ∑ v, x (i,v) ≤ 1) :
    pmfExpect μ (NonmonotoneSubmod.Shared.F f) ≤
      f Y + ∑ i ∈ Q, ∑ v, (choice μ i (some v)).toReal * setMarginal f {(i,v)} Y := by
  classical
  let M (e : Fin n × Fin p) := setMarginal f {e} Y
  let W (x : Point n p) := (μ x).toReal
  have hcube x (hx : x ∈ μ.support) e : 0 ≤ x e ∧ x e ≤ 1 := by
    refine ⟨hn x hx e,?_⟩
    obtain ⟨i,v⟩ := e
    exact (single_le_sum (fun d _ => hn x hx (i,d)) (mem_univ v)).trans (hr x hx i)
  have hW : Summable W := ENNReal.summable_toReal (by rw [μ.tsum_coe];simp)
  have hsum : ∑' x, W x = 1 := by simp only [W,←ENNReal.tsum_toReal_eq (μ.apply_ne_top),μ.tsum_coe,ENNReal.toReal_one]
  have sm (e) : Summable (fun x => W x * x e) := by
    apply Summable.of_nonneg_of_le _ _ hW
    · intro x
      by_cases h : x ∈ μ.support
      · exact mul_nonneg ENNReal.toReal_nonneg (hn _ h _)
      · simp [W,show μ x = 0 from not_ne_iff.mp h]
    · intro x
      by_cases h : x ∈ μ.support
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hcube _ h _).2
      · simp [W,show μ x = 0 from not_ne_iff.mp h]
  have avg (i : Fin n) (v : Fin p) : ∑' x, W x * x (i,v) = (choice μ i (some v)).toReal := by
    unfold choice
    rw [PMF.bind_apply,ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (μ.apply_ne_top _) (PMF.apply_ne_top _ _))]
    apply tsum_congr
    intro x
    by_cases h : x ∈ μ.support
    · have hh : (∀ d, 0 ≤ x (i,d)) ∧ ∑ d, x (i,d) ≤ 1 := ⟨fun d => hn _ h _,hr _ h i⟩
      simp [W,selectOpt,hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hn _ h _)]
    · simp [W,show μ x = 0 from not_ne_iff.mp h]
  let bound (x : Point n p) := W x * f Y + ∑ i ∈ Q, ∑ v, (W x * x (i,v)) * M (i,v)
  have hsm (i : Fin n) : Summable (fun x => ∑ v, (W x * x (i,v)) * M (i,v)) :=
    summable_sum (fun v _ => (sm (i,v)).mul_right _)
  have sb : Summable bound := (hW.mul_right _).add (summable_sum (fun i _ => hsm i))
  have hub (x) : W x * NonmonotoneSubmod.Shared.F f x ≤ bound x := by
    by_cases h : x ∈ μ.support
    · have hh := mul_le_mul_of_nonneg_left (frac_upper hf x (hcube x h) Y) (show 0 ≤ W x from ENNReal.toReal_nonneg)
      simp only [Fintype.sum_prod_type,mul_add,mul_sum,←mul_assoc] at hh
      apply hh.trans_eq
      congr 1
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp [hz x h (i,_) hi]
    · simp [bound,W,show μ x = 0 from not_ne_iff.mp h]
  have hnn (x) : 0 ≤ W x * NonmonotoneSubmod.Shared.F f x := by
    by_cases h : x ∈ μ.support
    · apply mul_nonneg ENNReal.toReal_nonneg (sum_nonneg _)
      intro S _
      apply mul_nonneg (hf.1 ▸ hf.2.1 _ _ (empty_subset S)) (prod_nonneg _)
      intro e _; split <;> linarith [(hcube x h e).1,(hcube x h e).2]
    · simp [W,show μ x = 0 from not_ne_iff.mp h]
  apply (Summable.tsum_le_tsum hub (.of_nonneg_of_le hnn hub sb) sb).trans_eq
  unfold bound
  rw [Summable.tsum_add (hW.mul_right _) (summable_sum fun i _ => hsm i),tsum_mul_right,hsum,one_mul,
    Summable.tsum_finsetSum (fun i _ => hsm i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Summable.tsum_finsetSum (fun v _ => (sm (i,v)).mul_right _)]
  simp only [tsum_mul_right,avg,M]

private abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
private lemma swap_reveal {n : ℕ} (π : PermN n) (k a : Fin n) (L : ℕ)
    (hk : k.val < L) (ha : a.val < L) :
    revealed (π * Equiv.swap k a) L = revealed π L := by
  classical
  have pres (i : Fin n) : (Equiv.swap k a i).val < L ↔ i.val < L := by
    by_cases e : i = k
    · subst i; simp [hk,ha]
    by_cases e' : i = a
    · subst i; simp [hk,ha]
    simp [Equiv.swap_apply_of_ne_of_ne e e']
  ext x
  simp only [revealed,mem_image,mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(pres i).mpr hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Equiv.swap k a i,(pres i).mpr hi,by simp⟩

private lemma sum_mass {D : Type} [Fintype D] (P : PMF D) : ∑ d, (P d).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [←ENNReal.toReal_sum (fun d _ => P.apply_ne_top d),h,ENNReal.toReal_one]

private lemma draw_prod {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (f : Fin n → Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * ∏ i, f i (o i)) =
      ∏ i, ∑ d, (P i d).toReal * f i d := by
  simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (d : Option D) => (P i d).toReal * f i d)).symm

private lemma draw_one {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (k : Fin n) (f : Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * f (o k)) = ∑ d, (P k d).toReal * f d := by
  have h := draw_prod P (fun i d => if i = k then f d else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  have eq (i : Fin n) : (∑ d, (P i d).toReal * (if i=k then f d else 1)) =
      if i=k then ∑ d, (P i d).toReal*f d else 1 := by
    split <;> simp_all [sum_mass]
  simp only [eq,Fintype.prod_ite_eq']

private lemma run_mass {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (π : Equiv.Perm (Fin n)) (b : Bool) (o : Fin n → Option D) :
    runDist P (π,b,o) = PMF.uniformOfFintype _ π * (PMF.uniformOfFintype Bool b * drawDist (P π) o) := by
  classical
  simp [runDist, PMF.pure_apply, Prod.ext_iff, mul_ite]
  rw [Finset.sum_eq_single π]
  · cases b <;> simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp


private lemma average {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (f : Equiv.Perm (Fin n) → (Fin n → Option D) → ℝ) :
    SubmodGAPRandOrder.expect (runDist P) (fun r => f r.1 r.2.2) =
      ((Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹) * ∑ π, ∑ o, (drawDist (P π) o).toReal * f π o := by
  classical
  simp only [SubmodGAPRandOrder.expect,Fintype.sum_prod_type,Fintype.sum_bool,run_mass,
    PMF.uniformOfFintype_apply,Fintype.card_bool,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro o _
  ring


private abbrev leftPart {n : ℕ} (L : ℕ) := {i : Fin n // i.val < L}
private abbrev rightPart {n : ℕ} (L : ℕ) := {i : Fin n // ¬ i.val < L}
private noncomputable def suffixE {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (g : (Fin n → Option D) → ℝ) :=
  ∑ b : rightPart (n:=n) L → Option D, (∏ i, (P i.val (b i)).toReal) *
      g (fun i => if h : i.val < L then none else b ⟨i,h⟩)

private lemma split_draw {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (f g : (Fin n → Option D) → ℝ)
    (hf : ∀ o o', (∀ i : Fin n, i.val < L → o i = o' i) → f o = f o')
    (hg : ∀ o o', (∀ i : Fin n, L ≤ i.val → o i = o' i) → g o = g o') :
    (∑ o, (drawDist P o).toReal * (f o * g o)) =
      (∑ o, (drawDist P o).toReal * f o) * suffixE L P g := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i.val < L) (fun _ => Option D)
  let A := leftPart (n:=n) L → Option D
  let B := rightPart (n:=n) L → Option D
  let wa (a : A) := ∏ i, (P i.val (a i)).toReal
  let wb (b : B) := ∏ i, (P i.val (b i)).toReal
  let X (a : A) := f (fun i => if h : i.val < L then a ⟨i,h⟩ else none)
  let Y (b : B) := g (fun i => if h : i.val < L then none else b ⟨i,h⟩)
  have wf (a : A) (b : B) : (drawDist P (e.symm (a,b))).toReal = wa a * wb b := by
    simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod]
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i.val < L)]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;> simp [e,wa,wb,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]
  have xf (a : A) (b : B) : f (e.symm (a,b)) = X a := by
    apply hf;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,hi]
  have yg (a : A) (b : B) : g (e.symm (a,b)) = Y b := by
    apply hg;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,not_lt.mpr hi]
  have mass (i) : ∑ d, (P i d).toReal = 1 := by
    have h := (P i).tsum_coe
    rw [tsum_fintype] at h
    rw [←ENNReal.toReal_sum (fun d _ => (P i).apply_ne_top d),h,ENNReal.toReal_one]
  have total : ∑ b, wb b = 1 := by
    dsimp [wb]
    rw [←Fintype.prod_sum (fun (i : rightPart (n:=n) L) (d : Option D) => (P i.val d).toReal)]; simp only [mass,prod_const_one]
  change _ = _ * ∑ b, wb b * Y b
  rw [←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * (f o*g o)),
      ←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * f o)]
  simp only [Fintype.sum_prod_type,wf,xf,yg]
  have aux (a : A) : ∑ b, wa a * wb b * X a = wa a * X a := by
    simp_rw [mul_right_comm (wa a) _ (X a),←mul_sum,total,mul_one]
  change (∑ a : A, ∑ b : B, wa a * wb b * (X a * Y b)) = (∑ a : A, ∑ b : B, wa a * wb b * X a) * _
  simp_rw [aux]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private lemma inclusion {n : ℕ} (k i : Fin n) :
    (∑ π : PermN n, if i ∈ revealed π (k.val+1) then (1:ℝ) else 0) =
      ((k.val+1:ℕ):ℝ) / n * (Fintype.card (PermN n):ℝ) := by
  classical
  let Q (π : PermN n) := revealed π (k.val+1)
  have card (π) : (Q π).card = k.val+1 := by
    unfold Q revealed
    rw [card_image_of_injective _ π.injective]
    rw [show univ.filter (fun j : Fin n => j.val < k.val+1) = Iic k by ext j;simp only [mem_filter,mem_univ,true_and,Nat.lt_succ_iff,mem_Iic];rfl]
    exact Fin.card_Iic k
  let N (a : Fin n) := ∑ π : PermN n, if a ∈ Q π then (1:ℝ) else 0
  have inv (a : Fin n) : N a = N i := by
    let E := Equiv.mulLeft (Equiv.swap i a)
    have h := Equiv.sum_comp E (fun π : PermN n => if a ∈ Q π then (1:ℝ) else 0)
    unfold N
    rw [←h]
    apply sum_congr rfl
    intro π _
    change (if a ∈ Q (Equiv.swap i a * π) then _ else _) = _
    have iff : a ∈ Q (Equiv.swap i a * π) ↔ i ∈ Q π := by
      unfold Q revealed
      simp only [mem_image,Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨j,hj,(Equiv.swap i a).injective (he.trans (Equiv.swap_apply_left i a).symm)⟩
      · rintro ⟨j,hj,he⟩
        exact ⟨j,hj,by simp [he]⟩
    simp [iff]
  have h : ∑ a, N a = ∑ π : PermN n, ((k.val+1:ℕ):ℝ) := by
    unfold N
    rw [sum_comm]
    apply sum_congr rfl
    intro π _
    rw [←sum_filter,show univ.filter (fun i => i ∈ Q π) = Q π by ext;simp]
    simp [card]
  simp only [inv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change N i = _
  rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast (by have := k.isLt;omega : n ≠ 0))]
  simpa [mul_comm] using h

private lemma prefix_value {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ)
    (hf : ForestRoundingNSW.Rounding.IsNMS f) (S : Finset (Fin n × Fin p)) (k : Fin n) :
    ((k.val+1:ℕ):ℝ) / n * (Fintype.card (PermN n):ℝ) * f S ≤
      ∑ π : PermN n, f (S.filter (fun e => e.1 ∈ revealed π (k.val+1))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [show f ∅ = 0 from hf.1]
  | @insert a S ha ih =>
    let Δ := f (insert a S) - f S
    let R (π : PermN n) := S.filter (fun e => e.1 ∈ revealed π (k.val+1))
    have step (π : PermN n) : f (R π) + (if a.1 ∈ revealed π (k.val+1) then (1:ℝ) else 0)*Δ ≤
        f ((insert a S).filter (fun e => e.1 ∈ revealed π (k.val+1))) := by
      by_cases h : a.1 ∈ revealed π (k.val+1)
      · simp only [filter_insert, h, if_true,one_mul]
        have hh := hf.2.2 (insert a (R π)) S
        have su : R π ⊆ S := filter_subset _ _
        have hU : insert a (R π) ∪ S = insert a S := by rw [insert_union,union_eq_right.mpr su]
        have hI : R π ⊆ insert a (R π) ∩ S := fun e he => mem_inter.mpr ⟨mem_insert_of_mem he,su he⟩
        rw [hU] at hh
        have hm := hf.2.1 _ _ hI
        change f (R π) + (f (insert a S)-f S) ≤ f (insert a (R π))
        linarith
      · simp [R,filter_insert,h]
    have h := sum_le_sum (fun π (_ : π ∈ univ) => step π)
    rw [sum_add_distrib,←sum_mul,inclusion] at h
    change _ ≤ ∑ π, f (R π) at ih
    dsimp [Δ] at h
    linarith

private lemma after_congr {n p : ℕ} (t s : ℕ) (π π' : PermN n) (o o' : Fin n → Option (Fin p))
    (hp : ∀ i : Fin n, s ≤ i.val → π i = π' i)
    (ho : ∀ i : Fin n, s ≤ i.val → o i = o' i) : yAfter t π o s = yAfter t π' o' s := by
  apply biUnion_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [tentSet,tentAgent,ho i h,hp i h]


private lemma prefix_eq {n : ℕ} (k : Fin n) (H : PermN n → Fin n → ℝ)
    (hinv : ∀ π a, a ≤ k → ∀ i, H (π * Equiv.swap k a) i = H π i) :
    ((k.val+1:ℕ):ℝ) * (∑ π, H π (π k)) = ∑ π, ∑ i ∈ revealed π (k.val+1), H π i := by
  classical
  have eq (a : Fin n) (ha : a ≤ k) : (∑ π, H π (π k)) = ∑ π, H π (π a) := by
    rw [←Equiv.sum_comp (Equiv.mulRight (Equiv.swap k a)) (fun π : PermN n => H π (π k))]
    apply sum_congr rfl
    intro π _
    change H (π * Equiv.swap k a) ((π * Equiv.swap k a) k) = _
    simp [hinv _ _ ha]
  have card := Fin.card_Iic k
  calc
    _ = ∑ a ∈ Iic k, ∑ π, H π (π k) := by simp [card]
    _ = ∑ a ∈ Iic k, ∑ π, H π (π a) := sum_congr rfl (fun a ha => eq a (mem_Iic.mp ha))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro π _
      unfold revealed
      rw [sum_image π.injective.injOn]
      apply sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [mem_Iic,mem_filter,mem_univ,true_and,Nat.lt_succ_iff]
      rfl

private lemma suffix_const {n p : ℕ} (L : ℕ) (P : Fin n → PMF (Option (Fin p))) (c : ℝ) :
    suffixE L P (fun _ => c) = c := by
  have h := split_draw L P (fun _ => 1) (fun _ => c) (by simp) (by simp)
  simpa only [mul_one,one_mul,←sum_mul,sum_mass] using h.symm

private noncomputable def roundP {n p : ℕ} (sub : Finset (Fin n) → PMF (Point n p)) (t : ℕ)
    (π : PermN n) (k : Fin n) : PMF (Option (Fin p)) :=
  if t ≤ k.val then choice (sub (revealed π (k.val+1))) (π k) else PMF.pure none

private lemma round_bound {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ) (hf : NMS f)
    (sub : Finset (Fin n) → PMF (Point n p)) (t : ℕ) (k : Fin n) (ht : t ≤ k.val)
    (V : Finset (Fin n) → ℝ)
    (hV : ∀ Q Y, V Q ≤ f Y + ∑ i ∈ Q, ∑ v, (choice (sub Q) i (some v)).toReal * setMarginal f {(i,v)} Y) :
    ((Fintype.card (PermN n):ℝ)⁻¹) * (∑ π, V (revealed π (k.val+1))) ≤
        SubmodGAPRandOrder.expect (runDist (roundP sub t)) (fun r => f (yAfter t r.1 r.2.2 (k.val+1))) +
        ((k.val+1:ℕ):ℝ) * SubmodGAPRandOrder.expect (runDist (roundP sub t)) (fun r =>
          setMarginal f (tentSet t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))) := by
  classical
  let L := k.val+1
  let Q (π : PermN n) := revealed π L
  let P := roundP sub t
  let Y (π : PermN n) (o : Fin n → Option (Fin p)) := yAfter t π o L
  let A (π : PermN n) := suffixE L (P π) (fun o => f (Y π o))
  let M (π : PermN n) (i : Fin n) (v : Fin p) (o : Fin n → Option (Fin p)) := setMarginal f {(i,v)} (Y π o)
  let H (π : PermN n) (i : Fin n) := ∑ v, (choice (sub (Q π)) i (some v)).toReal * suffixE L (P π) (M π i v)
  have ycon π o o' (h : ∀ j : Fin n, L ≤ j.val → o j = o' j) :
      Y π o = Y π o' := after_congr _ _ _ _ _ _ (fun _ _ => rfl) h
  have hA π : (∑ o, (drawDist (P π) o).toReal * f (Y π o)) = A π := by
    simpa only [one_mul,mul_one,sum_mass] using split_draw L (P π) (fun _ => 1)
      (fun o => f (Y π o)) (by simp) (fun o o' h => congrArg f (ycon π o o' h))
  have hH π : (∑ o, (drawDist (P π) o).toReal * setMarginal f (tentSet t π o k) (Y π o)) = H π (π k) := by
    let ind (v : Fin p) (o : Fin n → Option (Fin p)) : ℝ := if o k = some v then 1 else 0
    have gain o : setMarginal f (tentSet t π o k) (Y π o) = ∑ v, ind v o * M π (π k) v o := by
      cases e : o k <;> simp [tentSet,tentAgent,ht,e,ind,M,setMarginal,ite_mul]
    simp_rw [gain,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [split_draw L (P π) (ind v) (M π (π k) v)
      (fun o o' h => by simp only [ind,h k (by dsimp [L];omega)])
      (fun o o' h => by simp only [M,ycon π o o' h])]
    congr 1
    rw [show (∑ o, (drawDist (P π) o).toReal * ind v o) = ∑ d, ((P π k) d).toReal * (if d=some v then 1 else 0) from draw_one (P π) k (fun d => if d=some v then 1 else 0)]
    simp [mul_ite,P,roundP,ht,Q,L]
  have inv π (a : Fin n) (ha : a ≤ k) i : H (π * Equiv.swap k a) i = H π i := by
    have hq : Q (π * Equiv.swap k a) = Q π := swap_reveal _ _ _ _ (by dsimp [L];omega) (Nat.lt_succ_of_le ha)
    have pi' (u : Fin n) (hu : L ≤ u.val) : (π * Equiv.swap k a) u = π u := by
      have hu' : k.val < u.val := hu
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne] <;> (intro eq;subst u;omega)
    have p' (u : Fin n) (hu : L ≤ u.val) : P (π * Equiv.swap k a) u = P π u := by
      have hu' : k.val < u.val := hu
      simp only [P,roundP,pi' u hu,swap_reveal π k a (u.val+1) (by omega) (by exact Nat.lt_succ_of_le (ha.trans hu'.le))]
    unfold H
    rw [hq]
    apply sum_congr rfl
    intro v _
    congr 1
    unfold suffixE
    apply sum_congr rfl
    intro b _
    simp only [M,Y,show ∀ o, yAfter t (π * Equiv.swap k a) o L = yAfter t π o L from fun o => after_congr _ _ _ _ o o pi' (fun _ _ => rfl)]
    congr 1
    apply prod_congr rfl
    intro u _
    rw [p' u.val (le_of_not_gt u.property)]
  have per π : V (Q π) ≤ A π + ∑ i ∈ Q π, H π i := by
    rw [←suffix_const L (P π) (V (Q π))]
    let S := suffixE L (P π)
    let y := fun o => f (Y π o)
    let c (i : Fin n) (v : Fin p) := (choice (sub (Q π)) i (some v)).toReal
    have add (a b) : S (fun o => a o + b o) = S a + S b := by
      unfold S suffixE
      simp_rw [mul_add,sum_add_distrib]
    have smul (a : ℝ) (b) : S (fun o => a*b o) = a*S b := by
      unfold S suffixE
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    have sums {α : Type} (T : Finset α) (z : α → _ → ℝ) :
        S (fun o => ∑ i ∈ T, z i o) = ∑ i ∈ T, S (z i) := by
      unfold S suffixE
      simp_rw [mul_sum]
      rw [sum_comm]
    calc
      _ ≤ S (fun o => y o + ∑ i ∈ Q π, ∑ v, c i v * M π i v o) := by
        apply sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hV (Q π) _) (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      _ = _ := by
        rw [add,sums]
        simp_rw [sums,smul]
        rfl
  rw [average P (fun π o => f (Y π o)),average P (fun π o => setMarginal f (tentSet t π o k) (Y π o))]
  simp_rw [hA,hH]
  rw [mul_left_comm,←mul_add,prefix_eq k H inv,←sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => per π) (by positivity)

private lemma compare_round {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ) (hf : NMS f)
    (sub : Finset (Fin n) → PMF (Point n p)) (β : ℝ) (hb : 0 ≤ β) (S : Finset (Fin n × Fin p))
    (hn : ∀ Q x, x ∈ (sub Q).support → ∀ e, 0 ≤ x e)
    (hz : ∀ Q x, x ∈ (sub Q).support → ∀ e : Fin n × Fin p, e.1 ∉ Q → x e = 0)
    (hr : ∀ Q x, x ∈ (sub Q).support → ∀ i, ∑ v, x (i,v) ≤ 1)
    (approx : ∀ Q : Finset (Fin n), β * f (S.filter (fun e => e.1 ∈ Q)) ≤
      pmfExpect (sub Q) (NonmonotoneSubmod.Shared.F f))
    (t ℓ : ℕ) (hl : t+1 ≤ ℓ ∧ ℓ ≤ n) :
    β/n * f S - 1/ℓ * SubmodGAPRandOrder.expect (runDist (roundP sub t))
        (fun r => f (yAfter t r.1 r.2.2 ℓ)) ≤
      SubmodGAPRandOrder.expect (runDist (roundP sub t)) (fun r =>
        setMarginal f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ)) := by
  classical
  let k : Fin n := ⟨ℓ-1,by omega⟩
  have hk : k.val+1 = ℓ := by dsimp [k];omega
  let C : ℝ := Fintype.card (PermN n)
  have hC : 0 < C := by dsimp [C];positivity
  have hl' : (0:ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have h := round_bound f hf sub t k (by dsimp [k];omega)
    (fun Q => β * f (S.filter (fun e => e.1 ∈ Q))) (fun Q Y =>
      (approx Q).trans (approx_marg f hf _ Q Y (hn Q) (hz Q) (hr Q)))
  have hv := prefix_value f hf S k
  rw [hk] at hv
  simp only [hk,←mul_sum] at h
  have hat (π : PermN n) (o : Fin n → Option (Fin p)) : yAt t π o ℓ = tentSet t π o k := by
    simp [yAt,k,show 1 ≤ ℓ ∧ ℓ ≤ n by omega]
  simp_rw [hat]
  have hval := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hb) (inv_nonneg.mpr hC.le)).trans h
  change C⁻¹ * (β * ((ℓ:ℝ) / n * C * f S)) ≤ _ at hval
  have eq : C⁻¹ * (β * ((ℓ:ℝ) / n * C * f S)) = (ℓ:ℝ) * (β / n * f S) := by
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hC.ne',hn] <;> ring
  rw [eq] at hval
  apply le_of_mul_le_mul_left _ hl'
  rw [mul_sub,←mul_assoc _ (1/_),mul_one_div_cancel hl'.ne',one_mul]
  linarith

private lemma gap_comparator {n m : ℕ} (I : Instance n m) :
    ∃ S : Finset (Fin n × Fin m), I.opt = I.f S ∧
      ∀ Q : Finset (Fin n), I.f (S.filter (fun e => e.1 ∈ Q)) ≤ I.optOn Q := by
  classical
  obtain ⟨S,hS,he⟩ := exists_mem_eq_sup'
    (show (univ.filter (fun S => I.FeasibleOn univ S)).Nonempty from
      ⟨∅,by simpa using I.feasibleOn_empty univ⟩) I.f
  have hf := (mem_filter.mp hS).2.1
  refine ⟨S,he,fun Q => le_sup' I.f (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
  refine ⟨⟨fun j => ?_,fun i => ?_⟩,fun e he => (mem_filter.mp he).2⟩
  · apply le_trans _ (hf.1 j)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    exact fun i _ _ => I.c_nonneg _ _
  · apply le_trans _ (hf.2 i)
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))

theorem solution {n m : ℕ} (I : Instance n m) (sub : Subroutine n m) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsub : IsApproxSubroutine sub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) :
    β / n * I.opt - 1 / ℓ * SubmodGAPRandOrder.expect (gapRunDist I sub t) (fun r => I.f (yAfter t r.1 r.2.2 ℓ)) ≤
      SubmodGAPRandOrder.expect (gapRunDist I sub t)
        (fun r => setMarginal I.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ)) := by
  obtain ⟨S,hS,hr⟩ := gap_comparator I
  rw [hS]
  exact compare_round I.f I.f_nms (sub I) β hβ0 S
    (fun Q x h => ((hsub.2 I Q).1 x h).1)
    (fun Q x h => ((hsub.2 I Q).1 x h).2.1)
    (fun Q x h => ((hsub.2 I Q).1 x h).2.2.2)
    (fun Q => (mul_le_mul_of_nonneg_left (hr Q) hβ0).trans (hsub.2 I Q).2) t ℓ hℓ
