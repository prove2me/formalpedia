-- Prove2me | solution 1 for RennerKoenig.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:27:12.590079+00:00
-- url     : https://prove2.me/submissions/fad0dfc1-ba88-4f77-a553-d712d41bd58b

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_88.hex_86.Def_RennerKoenig_chosenBasis
import Definitions.hex_82.hex_d4.Def_RennerKoenig_hsNonUnif
import Definitions.hex_d8.hex_8e.Def_RennerKoenig_S2
import Definitions.hex_f3.hex_0b.Def_RennerKoenig_IsTwoUniversal
import Definitions.hex_a1.hex_44.Def_RennerKoenig_IndepOf
import Theorems.hex_62.hex_90.Thm_RennerKoenig_lemma_4_6

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace

open ContinuousLinearMap
open scoped ComplexOrder ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem parseval_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have hh := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert hh using 1
  · ext i
    change _ = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [mul_comm, ← inner_conj_symm x (b i), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖x‖^2 = ((Complex.ofReal ‖x‖)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem density_norm {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) : ‖T‖ ≤ 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left, hs, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖^2) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re] using (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  have bound : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hsq := (parseval_sq b (S x)).summable.tsum_le_tsum
      (g := fun i => ‖S (b i)‖^2*‖x‖^2) (fun i => by
        rw [← adjoint_inner_left, hs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) 2) (mass.summable.mul_right _)
    simpa [(parseval_sq b (S x)).tsum_eq, tsum_mul_right, mass.tsum_eq] using hsq
  rw [← hs2]; exact (norm_mul_le _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr bound) (norm_nonneg S)])

private theorem block_norm {α : Type*} (x : α) (T : H →L[ℂ] H) : ‖block x T‖ ≤ ‖T‖ := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 x
  have hj : ‖J‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun v => by
    simp [J,lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)])
  change ‖J ∘L T ∘L J.adjoint‖ ≤ _
  calc
    _ ≤ ‖J‖ * (‖T‖ * ‖J.adjoint‖) := (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) := by rw [adjoint.norm_map]; gcongr
    _ = _ := by ring

private theorem weighted_sum {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hF : ∀ i, ‖F i‖ ≤ 1) : Summable (fun i => ((P i).toReal : ℂ) • F i) :=
  (ENNReal.summable_toReal P.tsum_coe_ne_top).of_norm_bounded (fun i => by
    rw [norm_smul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hF i))

private theorem weighted_cond {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (E : Set Ω) :
    ((prob P E : ℝ) : ℂ) • cond P F E = ∑' v : E, ((P v).toReal : ℂ) • F v := by
  classical
  rw [RennerKoenig.cond, smul_smul, ← tsum_subtype]
  by_cases h : prob P E = 0
  · have hsum := (ENNReal.summable_toReal P.tsum_coe_ne_top).subtype E
    have hz : ∑' v : E, (P v).toReal = 0 := by simpa [prob, ← tsum_subtype] using h
    have hv (i : E) : (P i).toReal = 0 := le_antisymm
      ((hsum.le_tsum i (fun _ _ => ENNReal.toReal_nonneg)).trans_eq hz) ENNReal.toReal_nonneg
    simp [h,hv]
  · simp [h]

private theorem rep_sum {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) (x : H) :
    HasSum (fun i => inner ℂ (v i) x • u i) (T x) := by
  apply Summable.hasSum_iff _ |>.2 (hr.2 x).symm
  apply (hr.1.mul_right ‖x‖).of_norm_bounded
  intro i
  rw [norm_smul]
  calc _ ≤ (‖v i‖*‖x‖)*‖u i‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm ..) (norm_nonneg _)
       _ = _ := by ring

private theorem pack_sum {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (u v : ι → H) (s : Set ι) (e : s → ℕ) (inj : Function.Injective e)
    (hz : ∀ i ∉ s, u i = 0 ∨ v i = 0) (f : H → H → M)
    (f0 : ∀ x, f x 0 = 0) (f1 : ∀ x, f 0 x = 0) {a : M}
    (h : HasSum (fun i => f (u i) (v i)) a) :
    HasSum (fun n => f (Function.extend e (fun i : s => u i) 0 n)
      (Function.extend e (fun i : s => v i) 0 n)) a := by
  classical
  have sub : Function.support (fun i => f (u i) (v i)) ⊆ s := by
    intro i hi; by_contra ho
    rcases hz i ho with h0 | h0
    · exact hi (by simp [h0,f1])
    · exact hi (by simp [h0,f0])
  have hh := (hasSum_subtype_iff_of_support_subset sub).mpr h
  have hz' (n : ℕ) (hn : n ∉ Set.range e) : f (Function.extend e (fun i : s => u i) 0 n)
      (Function.extend e (fun i : s => v i) 0 n) = 0 := by
    simp [Function.extend_apply' _ _ _ hn,f0]
  apply (inj.hasSum_iff hz').mp
  simpa [Function.comp_def,inj.extend_apply] using hh

private theorem pack {ι : Type*} (T : H →L[ℂ] H) (u v : ι → H)
    (hc : Summable fun i => ‖u i‖*‖v i‖)
    (hs : ∀ x, HasSum (fun i => inner ℂ (v i) x • u i) (T x)) :
    ∃ U V : ℕ → H, NuclearRepresentation T U V ∧
       (∑' n, ‖U n‖*‖V n‖) = ∑' i, ‖u i‖*‖v i‖ := by
  classical
  let s := Function.support (fun i => ‖u i‖*‖v i‖)
  letI := hc.countable_support.toEncodable
  let e := Encodable.encode (α := s)
  have inj : Function.Injective e := Encodable.encode_injective
  let U := Function.extend e (fun i : s => u i) 0
  let V := Function.extend e (fun i : s => v i) 0
  have hz (i : ι) (hi : i ∉ s) : u i = 0 ∨ v i = 0 := by
    change ¬ (‖u i‖*‖v i‖ ≠ 0) at hi
    simpa using not_not.mp hi
  have cc := pack_sum u v s e inj hz (fun a b => ‖a‖*‖b‖) (by simp) (by simp) hc.hasSum
  exact ⟨U,V,⟨cc.summable,fun x => (pack_sum u v s e inj hz (fun a b => inner ℂ b x • a) (by simp) (by simp) (hs x)).tsum_eq.symm⟩,cc.tsum_eq⟩

private theorem assemble {ι : Type*} (T : H →L[ℂ] H) (B : ι → H →L[ℂ] H)
    (u v : ι → ℕ → H) (hc : ∀ i, NuclearRepresentation (B i) (u i) (v i))
    (hcost : Summable (fun i => ∑' j, ‖u i j‖*‖v i j‖))
    (hT : ∀ x, HasSum (fun i => B i x) (T x)) :
    ∃ U V : ℕ → H, NuclearRepresentation T U V ∧
      (∑' j, ‖U j‖*‖V j‖) = ∑' i, ∑' j, ‖u i j‖*‖v i j‖ := by
  let a (p : ι × ℕ) := ‖u p.1 p.2‖*‖v p.1 p.2‖
  have ha : Summable a := (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ⟨fun i => (hc i).1,hcost⟩
  have hs (x : H) : HasSum (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) (T x) := by
    have hj : Summable (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) := by
      apply (ha.mul_right ‖x‖).of_norm_bounded
      intro p; rw [norm_smul]; dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (v p.1 p.2) x) (norm_nonneg (u p.1 p.2))]
    apply hj.hasSum_iff.mpr
    rw [← (hT x).tsum_eq, hj.tsum_prod' (fun i => (rep_sum (hc i) x).summable)]
    exact tsum_congr fun i => (rep_sum (hc i) x).tsum_eq
  obtain ⟨U,V,hr,he⟩ := pack T (fun p : ι × ℕ => u p.1 p.2) (fun p => v p.1 p.2) ha hs
  exact ⟨U,V,hr,he.trans (ha.tsum_prod' (fun i => (hc i).1))⟩

private theorem weigh_rep {T : H →L[ℂ] H} {u v} (hr : NuclearRepresentation T u v) (a : ℂ) :
    NuclearRepresentation (a • T) (fun i => a • u i) v ∧
    (∑' j, ‖a • u j‖*‖v j‖) = ‖a‖ * ∑' j, ‖u j‖*‖v j‖ := by
  constructor
  · constructor
    · simpa only [norm_smul,mul_assoc] using hr.1.mul_left ‖a‖
    · intro x
      change a • T x = _
      rw [← ((rep_sum hr x).const_smul a).tsum_eq]
      exact tsum_congr fun i => smul_comm a _ _
  · simp only [norm_smul,mul_assoc,tsum_mul_left]
  
private theorem density_rep {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H}
    (ht : ScutaruFid.IsDensityOperator b T) :
    ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ (∑' i, ‖u i‖*‖v i‖) = 1 := by
  obtain ⟨_,⟨hstar,hpos⟩,htrace⟩ := ht
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from hstar)
  have ht0 : 0 ≤ T := (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := hpos x; rw [← adjoint_inner_left T x x,hstar] at hh; exact hh⟩))
  let S := CFC.sqrt T
  have hs : S.adjoint = S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hs2 : S*S = T := CFC.sqrt_mul_sqrt_self T ht0
  have diag (x : H) : inner ℂ x (T x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left,hs,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  change (∑' i, inner ℂ (b i) (T (b i))) = 1 at htrace
  have summ : Summable (fun i => inner ℂ (b i) (T (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have mass : HasSum (fun i => ‖S (b i)‖*‖S (b i)‖) 1 := by
    simpa only [Complex.reCLM_apply,diag,Complex.ofReal_re,Complex.one_re,pow_two] using
      (summ.hasSum_iff.2 htrace).mapL Complex.reCLM
  obtain ⟨u,v,h,he⟩ := pack T (fun i => S (b i)) (fun i => S (b i)) mass.summable (fun x => by
    convert (b.hasSum_repr (S x)).mapL S using 1
    · ext i; simp only [map_smul,b.repr_apply_apply]
      rw [← adjoint_inner_left,hs]
    · rw [← hs2]; rfl)
  exact ⟨u,v,h,he.trans mass.tsum_eq⟩

private def BoundedRep (T : H →L[ℂ] H) (b : ℝ) : Prop :=
  ∃ u v : ℕ → H, NuclearRepresentation T u v ∧ (∑' j, ‖u j‖*‖v j‖) ≤ b

private theorem cap_mix {ι : Type*} (p b : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (F : ι → H →L[ℂ] H) (T : H →L[ℂ] H) (hr : ∀ i, BoundedRep (F i) (b i))
    (hs : Summable fun i => p i*b i) (ht : ∀ x, HasSum (fun i => (p i : ℂ) • F i x) (T x)) :
    BoundedRep T (∑' i, p i*b i) := by
  choose u v hrep hle using hr
  let U (i : ι) (j : ℕ) := (p i : ℂ) • u i j
  have wr i := weigh_rep (hrep i) (p i : ℂ)
  have hc i : (∑' j, ‖U i j‖*‖v i j‖) ≤ p i*b i := by
    change (∑' j, ‖(p i : ℂ) • u i j‖*‖v i j‖) ≤ _
    rw [(wr i).2,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hle i) (hp i)
  have summ := Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc hs
  obtain ⟨u',v',hh,eq⟩ := assemble T (fun i => (p i : ℂ) • F i) U v (fun i => (wr i).1) summ ht
  exact ⟨u',v',hh,eq.le.trans (summ.tsum_le_tsum hc hs)⟩

private theorem adj_single {α : Type*} [DecidableEq α] (i : α) (v : Reg α H) :
    (lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i).adjoint v = v i := by
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,lp.singleContinuousLinearMap_apply,lp.inner_single_left]

open scoped Classical in
private theorem block_action {α : Type*} (i : α) (T : H →L[ℂ] H) (v : Reg α H) :
    block i T v = lp.single 2 i (T (v i)) := by
  simp [block,comp_apply,adj_single,lp.singleContinuousLinearMap_apply]

private theorem block_rep {α : Type*} (i : α) {T : H →L[ℂ] H} {u v} (h : NuclearRepresentation T u v) :
    BoundedRep (block i T) (∑' j, ‖u j‖*‖v j‖) := by
  classical
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i
  have Jn (x : H) : ‖J x‖ = ‖x‖ := lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)) _ _
  refine ⟨fun j => J (u j),fun j => J (v j),⟨by simpa only [Jn] using h.1,?_⟩,by simp only [Jn,le_refl]⟩
  intro x
  have eq (j) : inner ℂ (J (v j)) x = inner ℂ (v j) (x i) := lp.inner_single_left _ _ _
  simp_rw [eq]
  rw [block_action]
  exact (by simpa only [map_smul] using ((rep_sum h (x i)).mapL J).tsum_eq.symm : J (T (x i)) = _)

private theorem reg_pair {α : Type*} (u v : Reg α H) :
    Summable (fun i => ‖u i‖*‖v i‖) ∧ ∑' i, ‖u i‖*‖v i‖ ≤ ‖u‖*‖v‖ := by
  have sq (w : Reg α H) : HasSum (fun i => ‖w i‖^2) (‖w‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) w
  have hb (s : Finset α) : ∑ i ∈ s, ‖u i‖*‖v i‖ ≤ ‖u‖*‖v‖ := by
    have hl (w : Reg α H) : Real.sqrt (∑ i ∈ s, ‖w i‖^2) ≤ ‖w‖ := by
      rw [Real.sqrt_le_iff]; exact ⟨norm_nonneg _, ((sq w).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq (sq w).tsum_eq⟩
    exact (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖u i‖) (fun i => ‖v i‖)).trans
      (mul_le_mul (hl u) (hl v) (Real.sqrt_nonneg _) (norm_nonneg _))
  exact ⟨summable_of_sum_le (fun _ => by positivity) hb, Real.tsum_le_of_sum_le (fun _ => by positivity) hb⟩

private noncomputable def sliceOp {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (i : α) : H →L[ℂ] H := ∑' a : X ⁻¹' {i}, ((P a).toReal : ℂ) • F a

private theorem avg_coord {Ω α : Type*} (P : PMF Ω) (X : Ω → α)
    (F : Ω → H →L[ℂ] H) (hF : ∀ i, ‖F i‖ ≤ 1) (v : Reg α H) (i : α) :
    avg P (withReg X F) v i = sliceOp P X F i (v i) := by
  classical
  let E := X ⁻¹' {i}
  have h := ((weighted_sum P (withReg X F) (fun j => (block_norm _ _).trans (hF j))).hasSum.mapL
    (ContinuousLinearMap.apply ℂ (Reg α H) v)).mapL (lp.evalCLM ℂ (fun _ : α => H) 2 i)
  have hs : Summable (fun j : E => ((P j).toReal : ℂ) • F j) := (weighted_sum P F hF).subtype E
  have hright := hs.hasSum.mapL (ContinuousLinearMap.apply ℂ H (v i))
  rw [← show lp.evalCLM ℂ (fun _ : α => H) 2 i ((ContinuousLinearMap.apply ℂ (Reg α H) v) (avg P (withReg X F))) =
    (avg P (withReg X F) v) i from rfl, avg, ← h.tsum_eq]
  change _ = (ContinuousLinearMap.apply ℂ H (v i)) (∑' j : E, ((P j).toReal : ℂ) • F j)
  rw [← hright.tsum_eq]
  change _ = ∑' j : E, ((P j).toReal : ℂ) • F j (v i)
  rw [tsum_subtype E (fun j => ((P j).toReal : ℂ) • F j (v i))]
  apply tsum_congr; intro j
  change ((P j).toReal : ℂ) • ((block (X j) (F j) v) i) = _
  rw [block_action,lp.single_apply]
  by_cases hi : X j=i
  · simp [E,hi,Pi.single_eq_same]
  · simp [E,hi,Pi.single_eq_of_ne (Ne.symm hi)]

private theorem avg_cap {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H)
    (hr : ∀ i, BoundedRep (F i) 1) (hn : ∀ i, ‖F i‖ ≤ 1) : BoundedRep (avg P F) 1 := by
  have hp := ENNReal.summable_toReal P.tsum_coe_ne_top
  have h := cap_mix (fun i => (P i).toReal) (fun _ => 1) (fun _ => ENNReal.toReal_nonneg) F _ hr
    (by simpa using hp) (fun x => (weighted_sum P F hn).hasSum.mapL (ContinuousLinearMap.apply ℂ H x))
  simpa [avg,← ENNReal.tsum_toReal_eq (fun i => P.apply_ne_top i), P.tsum_coe] using h

private theorem slice_cap {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hr : ∀ i, BoundedRep (F i) 1) (hn : ∀ i, ‖F i‖ ≤ 1) (x : α) : BoundedRep (sliceOp P X F x) 1 := by
  let E := X ⁻¹' {x}
  have hp := ENNReal.summable_toReal P.tsum_coe_ne_top
  have h := cap_mix (fun i : E => (P i).toReal) (fun _ => 1) (fun _ => ENNReal.toReal_nonneg)
    (fun i => F i) (sliceOp P X F x) (fun i => hr i) (by simp only [mul_one]; exact hp.subtype E)
    (fun v => ((weighted_sum P F hn).subtype E).hasSum.mapL (ContinuousLinearMap.apply ℂ H v))
  obtain ⟨u,v,hh,hc⟩ := h
  refine ⟨u,v,hh,hc.trans ?_⟩
  simp only [mul_one]
  have hsub := Summable.tsum_subtype_le (fun w => (P w).toReal) E (fun _ => ENNReal.toReal_nonneg) hp
  simpa [← ENNReal.tsum_toReal_eq (fun i => P.apply_ne_top i),P.tsum_coe] using hsub

private theorem positive_density {T : H →L[ℂ] H} (h : ScutaruFid.IsDensityOperator (chosenBasis H) T) : 0 ≤ T := by
  have sym := isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint T from h.2.1.1)
  exact (nonneg_iff_isPositive _).2 ((isPositive_iff_complex _).2
    (fun x => ⟨sym.coe_re_inner_apply_self x, by have hh := h.2.1.2 x; rw [← adjoint_inner_left T x x,h.2.1.1] at hh; exact hh⟩))

private theorem trace_rep {T : H →L[ℂ] H} {u v} (h : NuclearRepresentation T u v) :
    tr T = ∑' i, inner ℂ (v i) (u i) := by
  let b := chosenBasis H
  let I := (exists_hilbertBasis ℂ H).choose
  let z (n : ℕ) (i : I) := inner ℂ (v n) (b i) * inner ℂ (b i) (u n)
  have normz (n : ℕ) (i : I) : ‖z n i‖ = ‖(b.repr (v n)) i‖ * ‖(b.repr (u n)) i‖ := by
    dsimp only [z]; rw [norm_mul,b.repr_apply_apply,b.repr_apply_apply,norm_inner_symm (v n)]
  have row (n : ℕ) : Summable (fun i => ‖z n i‖) ∧ ∑' i, ‖z n i‖ ≤ ‖u n‖*‖v n‖ := by
    simp_rw [normz]
    simpa only [LinearIsometryEquiv.norm_map,mul_comm (‖v n‖)] using reg_pair (b.repr (v n)) (b.repr (u n))
  have hab : Summable (Function.uncurry z) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun i => norm_nonneg _)).mpr ⟨fun n => (row n).1,
      Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) (fun n => (row n).2) h.1⟩
  have col (i : I) : HasSum (fun n => z n i) (inner ℂ (b i) (T (b i))) := by
    simpa only [z,innerSL_apply_apply,inner_smul_right] using ((rep_sum h (b i)).mapL (innerSL ℂ (b i)))
  change ∑' i, inner ℂ (b i) (T (b i)) = _
  calc
    _ = ∑' i, ∑' n, z n i := tsum_congr fun i => (col i).tsum_eq.symm
    _ = ∑' n, ∑' i, z n i := hab.tsum_comm
    _ = _ := tsum_congr fun n => (b.hasSum_inner_mul_inner (v n) (u n)).tsum_eq

private theorem trace_family {ι : Type*} (T : H →L[ℂ] H) (u v : ι → H)
    (hc : Summable fun i => ‖u i‖*‖v i‖) (hs : ∀ x, HasSum (fun i => inner ℂ (v i) x • u i) (T x)) :
    HasSum (fun i => inner ℂ (v i) (u i)) (tr T) := by
  have habs : Summable (fun i => inner ℂ (v i) (u i)) :=
    hc.of_norm_bounded fun i => (norm_inner_le_norm ..).trans_eq (mul_comm ..)
  apply habs.hasSum_iff.mpr
  classical
  let s := Function.support (fun i => ‖u i‖*‖v i‖)
  letI := hc.countable_support.toEncodable
  let e := Encodable.encode (α := s)
  have inj : Function.Injective e := Encodable.encode_injective
  have hz (i : ι) (hi : i ∉ s) : u i = 0 ∨ v i = 0 := by
    change ¬ (‖u i‖*‖v i‖ ≠ 0) at hi; simpa using not_not.mp hi
  have cc := pack_sum u v s e inj hz (fun a b => ‖a‖*‖b‖) (by simp) (by simp) hc.hasSum
  have hr : NuclearRepresentation T (Function.extend e (fun i : s => u i) 0) (Function.extend e (fun i : s => v i) 0) :=
    ⟨cc.summable,fun x => (pack_sum u v s e inj hz (fun a b => inner ℂ b x • a) (by simp) (by simp) (hs x)).tsum_eq.symm⟩
  rw [trace_rep hr]
  exact (pack_sum u v s e inj hz (fun a b => inner ℂ b a) (by simp) (by simp) habs.hasSum).tsum_eq.symm

private theorem trace_abs {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) : ‖tr T‖ ≤ b := by
  obtain ⟨u,v,hr,hc⟩ := h
  rw [trace_rep hr]
  have le i := (norm_inner_le_norm (𝕜 := ℂ) (v i) (u i)).trans_eq (mul_comm ..)
  have ss := Summable.of_nonneg_of_le (fun i => norm_nonneg (inner ℂ (v i) (u i))) le hr.1
  exact (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum le hr.1).trans hc)

private theorem prod_left {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) (A : H →L[ℂ] H) :
    BoundedRep (A*T) (‖A‖*b) := by
  obtain ⟨u,v,hr,hc⟩ := h
  have le i : ‖A (u i)‖*‖v i‖ ≤ ‖A‖*(‖u i‖*‖v i‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
  have ss := Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) le (hr.1.mul_left _)
  refine ⟨fun i => A (u i),v,⟨ss,fun x => ?_⟩,?_⟩
  · change A (T x) = _
    simpa only [map_smul] using ((rep_sum hr x).mapL A).tsum_eq.symm
  · exact (ss.tsum_le_tsum le (hr.1.mul_left _)).trans (by rw [tsum_mul_left]; gcongr)

private theorem prod_right {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) (A : H →L[ℂ] H) :
    BoundedRep (T*A) (b*‖A‖) := by
  obtain ⟨u,v,hr,hc⟩ := h
  have le i : ‖u i‖*‖A.adjoint (v i)‖ ≤ (‖u i‖*‖v i‖)*‖A‖ := by
    have hh := A.adjoint.le_opNorm (v i)
    rw [adjoint.norm_map] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg (u i))]
  have ss := Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _)) le (hr.1.mul_right _)
  refine ⟨u,fun i => A.adjoint (v i),⟨ss,fun x => ?_⟩,?_⟩
  · change T (A x) = _
    simpa only [adjoint_inner_left] using hr.2 (A x)
  · exact (ss.tsum_le_tsum le (hr.1.mul_right _)).trans (by rw [tsum_mul_right]; gcongr)

private theorem trace_block {α : Type*} (i : α) {T : H →L[ℂ] H} {b : ℝ} (h : BoundedRep T b) :
    tr (block i T) = tr T := by
  classical
  obtain ⟨u,v,hr,_⟩ := h
  let J := lp.singleContinuousLinearMap ℂ (fun _ : α => H) 2 i
  have Jn (x : H) : ‖J x‖ = ‖x‖ := lp.norm_single (by norm_num : 0 < (2:ℝ≥0∞)) _ _
  have hh := trace_family (block i T) (fun j => J (u j)) (fun j => J (v j))
    (by simpa only [Jn] using hr.1) (fun x => by
      have he (j) : inner ℂ (J (v j)) x = inner ℂ (v j) (x i) := lp.inner_single_left _ _ _
      simp_rw [he]
      rw [block_action]
      change HasSum _ (J (T (x i)))
      simpa only [map_smul] using ((rep_sum hr (x i)).mapL J))
  rw [← hh.tsum_eq,trace_rep hr]
  apply tsum_congr; intro j
  change inner ℂ (lp.single (E := fun _ : α => H) 2 i (v j)) (lp.single (E := fun _ : α => H) 2 i (u j)) = _
  simp [lp.inner_single_left,lp.single_apply]

private theorem trace_total {ι : Type*} (T : H →L[ℂ] H) (B : ι → H →L[ℂ] H) (c : ι → ℝ)
    (hb : ∀ i, BoundedRep (B i) (c i)) (hc : Summable c) (ht : ∀ x, HasSum (fun i => B i x) (T x)) :
    HasSum (fun i => tr (B i)) (tr T) := by
  choose u v hr hle using hb
  let a (p : ι × ℕ) := ‖u p.1 p.2‖ * ‖v p.1 p.2‖
  have ha : Summable a := (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ⟨fun i => (hr i).1, Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) hle hc⟩
  have hs (x : H) : HasSum (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) (T x) := by
    have hj : Summable (fun p : ι × ℕ => inner ℂ (v p.1 p.2) x • u p.1 p.2) := by
      apply (ha.mul_right ‖x‖).of_norm_bounded
      intro p; rw [norm_smul]; dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (v p.1 p.2) x) (norm_nonneg (u p.1 p.2))]
    apply hj.hasSum_iff.mpr
    rw [← (ht x).tsum_eq, hj.tsum_prod' (fun i => (rep_sum (hr i) x).summable)]
    exact tsum_congr fun i => (rep_sum (hr i) x).tsum_eq
  exact (trace_family T (fun p : ι × ℕ => u p.1 p.2) (fun p => v p.1 p.2) ha hs).prod_fiberwise
    fun i => (trace_family (B i) (u i) (v i) (hr i).1 (rep_sum (hr i)))

private theorem finite_trace {α K : Type*} [Fintype α] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (F : α → K →L[ℂ] K) (hc : ∀ i, ∃ b, BoundedRep (F i) b) :
    tr (∑ i, F i) = ∑ i, tr (F i) := by
  choose b h using hc
  have hh := trace_total (∑ i, F i) F b h (hasSum_fintype _).summable
    (fun x => by simpa only [sum_apply] using hasSum_fintype (fun i => F i x))
  simpa only [tsum_fintype] using hh.tsum_eq.symm

private theorem finite_blocks {α : Type*} [Fintype α] (F : α → H →L[ℂ] H) (v : Reg α H) (i : α) :
    ((∑ i, block i (F i)) v) i = F i (v i) := by
  classical
  simp only [sum_apply,lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [block_action,lp.single_apply]
  · intro j _ hj; simp [block_action,lp.single_apply,Pi.single_eq_of_ne hj.symm]
  · simp

private theorem diagonal_sq_trace {α : Type*} [Fintype α] (F : α → H →L[ℂ] H) (D : Reg α H →L[ℂ] Reg α H)
    (act : ∀ v i, (D v) i = F i (v i)) (hc : ∀ i, ∃ c, BoundedRep (F i) c) :
    tr (D*D) = tr (∑ i, F i * F i) := by
  have eq : D*D = ∑ i, block i (F i * F i) := by
    ext1 v; apply lp.ext; funext i
    change D (D v) i = _
    rw [act,act,finite_blocks]; rfl
  have cap (i) : ∃ c, BoundedRep (F i*F i) c := by
    obtain ⟨c,h⟩ := hc i; exact ⟨_,prod_left h _⟩
  have cap' (i) : ∃ c, BoundedRep (block i (F i*F i)) c := by
    obtain ⟨_,u,v,hr,_⟩ := cap i; exact ⟨_,block_rep i hr⟩
  rw [eq,finite_trace _ cap',finite_trace _ cap]
  apply Finset.sum_congr rfl; intro i _
  obtain ⟨c,hh⟩ := cap i; exact trace_block i hh

private theorem tr_scale {T : H →L[ℂ] H} {c : ℝ} (hh : BoundedRep T c) (z : ℂ) :
    tr (z • T) = z*tr T := by
  obtain ⟨u,v,h,_⟩ := hh
  rw [trace_rep (weigh_rep h z).1,trace_rep h,← tsum_mul_left]
  exact tsum_congr fun i => inner_smul_right ..

private theorem bscale {T : H →L[ℂ] H} {c : ℝ} (hh : BoundedRep T c) (z : ℂ) : BoundedRep (z • T) (‖z‖*c) := by
  obtain ⟨u,v,h,hc⟩ := hh
  have hh := weigh_rep h z
  exact ⟨_,_,hh.1,hh.2.le.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))⟩

private theorem trace_weight {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (T : H →L[ℂ] H)
    (c : ℝ) (hr : ∀ i, BoundedRep (F i) c) (ht : ∀ x, HasSum (fun i => ((P i).toReal : ℂ) • F i x) (T x)) :
    HasSum (fun i => ((P i).toReal : ℂ) * tr (F i)) (tr T) := by
  let p (i : Ω) : ℂ := (P i).toReal
  have hb i : BoundedRep (p i • F i) ((P i).toReal*c) := by
    simpa [p,abs_of_nonneg ENNReal.toReal_nonneg] using bscale (hr i) (p i)
  have ha := trace_total T (fun i => p i • F i) _ hb ((ENNReal.summable_toReal P.tsum_coe_ne_top).mul_right c) ht
  simpa only [tr_scale (hr _) _,p] using ha

private theorem pair_average {Ω : Type*} (P : PMF Ω) (F : Ω → H →L[ℂ] H) (hr : ∀ i, BoundedRep (F i) 1)
    (hn : ∀ i, ‖F i‖ ≤ 1) :
    (tr (avg P F*avg P F)).re =
      ∑' i, (P i).toReal * ∑' j, (P j).toReal * (tr (F i*F j)).re := by
  let A := avg P F
  have avgH := (weighted_sum P F hn).hasSum
  have outer := trace_weight P (fun i => F i*A) (A*A) (1*‖A‖)
    (fun i => prod_right (hr i) A) (fun x => avgH.mapL (ContinuousLinearMap.apply ℂ H (A x)))
  have innerH (i) := trace_weight P (fun j => F i*F j) (F i*A) (‖F i‖*1)
    (fun j => prod_left (hr j) (F i)) (fun x => by
      change HasSum (fun j => ((P j).toReal : ℂ) • F i (F j x)) (F i ((avg P F) x))
      simpa only [avg,ContinuousLinearMap.apply_apply,map_smul,smul_apply] using
        (avgH.mapL (ContinuousLinearMap.apply ℂ H x)).mapL (F i))
  have h1 := Complex.hasSum_re outer
  simp only [Complex.re_ofReal_mul] at h1
  change (tr (A*A)).re = _
  rw [← h1.tsum_eq]
  apply tsum_congr; intro i
  congr 1
  simpa only [Complex.re_ofReal_mul] using (Complex.hasSum_re (innerH i)).tsum_eq.symm

private theorem positive_pair {A B : H →L[ℂ] H} (ha : 0 ≤ A) (hb : ScutaruFid.IsDensityOperator (chosenBasis H) B) :
    0 ≤ (tr (A*B)).re := by
  let b := chosenBasis H
  have pos := positive_density hb
  let S := CFC.sqrt B
  have hs : S.adjoint = S := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hs2 : S*S = B := CFC.sqrt_mul_sqrt_self _ pos
  have diag (x : H) : inner ℂ x (B x) = (‖S x‖^2 : ℝ) := by
    rw [← hs2]; change inner ℂ x (S (S x)) = _
    rw [← adjoint_inner_left,hs,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  have htrace : ∑' i, inner ℂ (b i) (B (b i)) = 1 := hb.2.2
  have summ : Summable (fun i => inner ℂ (b i) (B (b i))) := by
    by_contra hn; simp [tsum_eq_zero_of_not_summable hn] at htrace
  have cost : Summable (fun i => ‖S (b i)‖*‖S (b i)‖) := by
    simpa only [diag,Complex.ofReal_re,pow_two] using (Complex.hasSum_re summ.hasSum).summable
  have cs : Summable (fun i => ‖A (S (b i))‖*‖S (b i)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (cost.mul_left ‖A‖)
    intro i; rw [← mul_assoc]; gcongr; exact A.le_opNorm _
  have trh := trace_family (A*B) (fun i => A (S (b i))) (fun i => S (b i)) cs (fun x => by
    convert ((b.hasSum_repr (S x)).mapL S).mapL A using 1
    · ext i; simp only [map_smul,b.repr_apply_apply]; rw [← adjoint_inner_left,hs]
    · rw [← hs2]; rfl)
  rw [← (Complex.hasSum_re trh).tsum_eq]
  exact tsum_nonneg fun i => ((nonneg_iff_isPositive _).1 ha).re_inner_nonneg_right _

open scoped Classical in
private theorem block_mul {α : Type*} (x y : α) (A B : H →L[ℂ] H) :
    block x A * block y B = if x=y then block x (A*B) else 0 := by
  classical
  ext1 v
  change block x A (block y B v) = _
  by_cases he : x=y
  · subst y; simp [block_action,lp.single_apply,mul_apply_eq_comp]
  · simp [he,block_action,lp.single_apply,Pi.single_eq_of_ne he]

open scoped Classical in
private theorem purity {Ω α : Type*} (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hd : ∀ i, ScutaruFid.IsDensityOperator (chosenBasis H) (F i)) :
    (tr (avg P (withReg X F) * avg P (withReg X F))).re =
      ∑' i, (P i).toReal * ∑' j, (P j).toReal * (if X i=X j then (tr (F i*F j)).re else 0) := by
  classical
  have cap i : BoundedRep (F i) 1 := by obtain ⟨u,v,h,e⟩ := density_rep _ (hd i); exact ⟨u,v,h,e.le⟩
  have cap' i : BoundedRep (withReg X F i) 1 := by
    obtain ⟨u,v,h,e⟩ := density_rep _ (hd i); rw [← e]; exact block_rep (X i) h
  rw [pair_average P _ cap' (fun i => (block_norm _ _).trans (density_norm _ (hd i)))]
  apply tsum_congr; intro i; congr 1; apply tsum_congr; intro j; congr 1
  rw [withReg,withReg,block_mul]
  split_ifs
  · rw [trace_block _ (prod_left (cap j) (F i))]
  · simp [tr,operatorTrace]

private theorem cap_fin {α : Type*} [Fintype α] (F : α → H →L[ℂ] H)
    (h : ∀ i, ∃ c, BoundedRep (F i) c) : ∃ c, BoundedRep (∑ i, F i) c := by
  choose c hh using h
  exact ⟨_,cap_mix (fun _ => 1) c (by simp) F (∑ i, F i) hh (hasSum_fintype _).summable
    (fun x => by simpa [sum_apply] using hasSum_fintype (fun i => F i x))⟩

private theorem tr_subscale {U V : H →L[ℂ] H} {b c : ℝ} (hU : BoundedRep U b) (hV : BoundedRep V c) (a : ℂ) :
    tr (U - a • V) = tr U - a * tr V := by
  have hneg := bscale hV (-a)
  let F : Bool → H →L[ℂ] H := fun i => if i then U else (-a) • V
  let cap (i : Bool) := if i then b else ‖-a‖*c
  have hf (i : Bool) : BoundedRep (F i) (cap i) := by cases i <;> first | exact hU | exact hneg
  have add := trace_total (U+(-a) • V) F cap hf (hasSum_fintype _).summable (fun x => by
    apply (hasSum_fintype _).summable.hasSum_iff.mpr
    simp [F,tsum_fintype,add_comm,add_apply,smul_apply])
  have add' := add.tsum_eq.symm
  simp only [tsum_fintype,Fintype.sum_bool,F,if_true,if_false,Bool.false_eq_true] at add'
  rw [show U-a • V = U+(-a) • V by module,add']
  rw [tr_scale hV (-a)]; ring

private theorem hs_expand {Ω α : Type*} [Fintype α] (P : PMF Ω) (X : Ω → α) (F : Ω → H →L[ℂ] H)
    (hd : ∀ i, ScutaruFid.IsDensityOperator (chosenBasis H) (F i)) :
    hsNonUnif P X F = (tr (avg P (withReg X F)*avg P (withReg X F))).re -
      (Fintype.card α : ℝ)⁻¹ * (tr (avg P F*avg P F)).re := by
  classical
  let L := sliceOp P X F
  let A := avg P F
  have hn i := density_norm _ (hd i)
  have hr i : BoundedRep (F i) 1 := by
    obtain ⟨u,v,h,e⟩ := density_rep _ (hd i); exact ⟨u,v,h,e.le⟩
  have cap i : BoundedRep (L i) 1 := slice_cap P X F hr hn i
  have hh := RennerKoenig.lemma_4_6 P X F hd
  have eq (i) : (((prob P {w | X w=i})^2:ℝ):ℂ) • (RennerKoenig.cond P F {w | X w=i} * RennerKoenig.cond P F {w | X w=i}) = L i*L i := by
    change _ = sliceOp P X F i * sliceOp P X F i
    rw [show sliceOp P X F i = ((prob P {w | X w=i}:ℝ):ℂ) • RennerKoenig.cond P F {w | X w=i} from (weighted_cond P F _).symm]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two,Complex.ofReal_mul]
  simp_rw [eq] at hh
  obtain ⟨c,hc⟩ := cap_fin (fun i => L i*L i) (fun i => ⟨_,prod_left (cap i) _⟩)
  have hA := prod_left (avg_cap P F hr hn) A
  have sq := diagonal_sq_trace L (avg P (withReg X F)) (avg_coord P X F hn) (fun i => ⟨_,cap i⟩)
  change ((hsNonUnif P X F:ℝ):ℂ) = tr (∑ i, L i*L i - (Fintype.card α : ℂ)⁻¹ • (A*A)) at hh
  rw [tr_subscale hc hA,← sq] at hh
  have he := congrArg Complex.re hh
  simpa only [Complex.ofReal_re,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul] using he

private noncomputable def expect {Ω : Type*} (P : PMF Ω) (g : Ω → ℝ) := ∑' i, (P i).toReal*g i

private theorem weights {Ω : Type*} (P : PMF Ω) : HasSum (fun i => (P i).toReal) 1 := by
  apply (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum_iff.mpr
  rw [← ENNReal.tsum_toReal_eq (fun i => P.apply_ne_top i),P.tsum_coe,ENNReal.toReal_one]

private theorem ex_sum {Ω : Type*} (P : PMF Ω) {g : Ω → ℝ} {b : ℝ} (h : ∀ i, |g i| ≤ b) :
    Summable fun i => (P i).toReal*g i := by
  apply ((weights P).summable.mul_right b).of_norm_bounded
  intro i; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

private theorem ex_bound {Ω : Type*} (P : PMF Ω) {g : Ω → ℝ} {b : ℝ} (h : ∀ i, |g i| ≤ b) :
    |expect P g| ≤ b := by
  have hsum := ex_sum P (g := fun i => |g i|) (fun i => by rw [abs_abs]; exact h i)
  have le := (ex_sum P h).norm
  have eq i : ‖(P i).toReal*g i‖ = (P i).toReal*|g i| := by simp [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have hh := norm_tsum_le_tsum_norm le
  simp_rw [eq] at hh
  apply hh.trans
  have ub := hsum.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg) ((weights P).summable.mul_right b)
  simpa only [tsum_mul_right,(weights P).tsum_eq,one_mul] using ub

private theorem ex_swap {Ω : Type*} (P : PMF Ω) (f : Ω → Ω → ℝ) {C : ℝ} (hc : ∀ i j, |f i j| ≤ C) :
    expect P (fun i => expect P (f i)) = expect P (fun j => expect P (fun i => f i j)) := by
  let p (i : Ω) := (P i).toReal
  have hp i : 0 ≤ p i := ENNReal.toReal_nonneg
  have ps : Summable p := (weights P).summable
  have hp2 : Summable (fun v : Ω × Ω => p v.1 * p v.2) :=
    summable_mul_of_summable_norm ps.norm ps.norm
  have hab : Summable (Function.uncurry fun i j => p i*(p j*f i j)) := by
    apply (hp2.mul_right C).of_norm_bounded
    rintro ⟨i,j⟩
    change ‖p i*(p j*f i j)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hp i),abs_of_nonneg (hp j),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (hp _) (hp _))
  calc
    expect P (fun i => expect P (f i)) = ∑' i, ∑' j, p i*(p j*f i j) := by
      unfold expect
      apply tsum_congr; intro i; exact (show (∑' j, p i*(p j*f i j)) = p i*∑' j,p j*f i j from tsum_mul_left).symm
    _ = ∑' j, ∑' i, p i*(p j*f i j) := hab.tsum_comm.symm
    _ = _ := by
      apply tsum_congr; intro j
      change _ = p j * ∑' i, p i*f i j
      rw [← tsum_mul_left]; apply tsum_congr; intro i; ring

theorem solution {Ω Z S : Type*} [Fintype S] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : PMF Ω) (Zv : Ω → Z) (ρ : Ω → H →L[ℂ] H)
    (hρ : ∀ ω, ScutaruFid.IsDensityOperator (chosenBasis H) (ρ ω))
    (F : Ω → Z → S)
    (hF : IsTwoUniversal P F)
    (hind : IndepOf P F (fun ω => (Zv ω, ρ ω))) :
    ∑' ω₀, (P ω₀).toReal * hsNonUnif P (fun ω => F ω₀ (Zv ω)) ρ ≤
      (2 : ℝ) ^ (-S2 (avg P (withReg Zv ρ))) := by
  classical
  let k (i j : Ω) := (tr (ρ i*ρ j)).re
  have capρ i : BoundedRep (ρ i) 1 := by obtain ⟨u,v,h,e⟩ := density_rep _ (hρ i); exact ⟨u,v,h,e.le⟩
  have hn i := density_norm _ (hρ i)
  have hk i j : 0 ≤ k i j := positive_pair (positive_density (hρ i)) (hρ j)
  have kb i j : |k i j| ≤ 1 := (Complex.abs_re_le_norm _).trans ((trace_abs (prod_left (capρ j) (ρ i))).trans (by simpa using hn i))
  let base := expect P (fun i => expect P (k i))
  let good (i j : Ω) := if Zv i=Zv j then k i j else 0
  let hit (r i j : Ω) := if F r (Zv i)=F r (Zv j) then k i j else 0
  let m := (Fintype.card S : ℝ)⁻¹
  have nonm : 0 ≤ m := by dsimp [m]; positivity
  have bh (r i j) : |hit r i j| ≤ 1 := by dsimp [hit]; split_ifs <;> simp [kb]
  have bg (i j) : |good i j| ≤ 1 := by dsimp [good]; split_ifs <;> simp [kb]
  have bbase : |base| ≤ 1 := ex_bound P fun i => ex_bound P (kb i)
  have form (r : Ω) : hsNonUnif P (fun i => F r (Zv i)) ρ = expect P (fun i => expect P (hit r i)) - m*base := by
    rw [hs_expand P _ ρ hρ,purity P _ ρ hρ,pair_average P ρ capρ hn]; rfl
  have swap : expect P (fun r => expect P (fun i => expect P (hit r i))) =
      expect P (fun i => expect P (fun j => expect P (fun r => hit r i j))) := by
    rw [ex_swap P (fun r i => expect P (hit r i)) (fun r i => ex_bound P (bh r i))]
    congr 1; funext i
    exact ex_swap P (fun r j => hit r i j) (fun r j => bh r i j)
  have collision (i j : Ω) : expect P (fun r => hit r i j) ≤ good i j + m*k i j := by
    by_cases he : Zv i=Zv j
    · simp [hit,good,he,expect,tsum_mul_right,(weights P).tsum_eq,add_nonneg,mul_nonneg nonm (hk i j)]
    · have hp := hF (Zv i) (Zv j) he
      have eq : expect P (fun r => hit r i j) = prob P {r | F r (Zv i) = F r (Zv j)} * k i j := by
        rw [expect,prob,← tsum_mul_right]; apply tsum_congr; intro r
        by_cases h : F r (Zv i)=F r (Zv j) <;> simp [hit,h]
      rw [eq,show good i j=0 by simp [good,he],zero_add]
      exact mul_le_mul_of_nonneg_right hp (hk i j)
  have avg_add (f g : Ω → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
      expect P (fun i => f i+m*g i) = expect P f+m*expect P g := by
    unfold expect
    simp_rw [mul_add,show ∀ i, (P i).toReal*(m*g i)=m*((P i).toReal*g i) from fun _ => by ring]
    rw [(ex_sum P hf).tsum_add ((ex_sum P hg).mul_left _),tsum_mul_left]
  have mono (f g : Ω → ℝ) {a b : ℝ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) (hle : ∀ i, f i ≤ g i) :
      expect P f ≤ expect P g := (ex_sum P hf).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hle i) ENNReal.toReal_nonneg) (ex_sum P hg)
  have bdadd (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x+m*y| ≤ 1+m := by
    calc _ ≤ |x| + |m*y| := abs_add_le .. 
         _ ≤ _ := by rw [abs_mul,abs_of_nonneg nonm]; linarith [mul_le_mul_of_nonneg_left hy nonm]
  have row (i : Ω) : expect P (fun j => expect P (fun r => hit r i j)) ≤ expect P (good i)+ m*expect P (k i) := by
    rw [← avg_add _ _ (bg i) (kb i)]
    exact mono _ _ (fun j => ex_bound P (fun r => bh r i j)) (fun j => bdadd _ _ (bg i j) (kb i j)) (collision i)
  have H := mono _ _ (fun i => ex_bound P (fun j => ex_bound P (fun r => bh r i j)))
    (fun i => bdadd _ _ (ex_bound P (bg i)) (ex_bound P (kb i))) row
  rw [avg_add _ _ (fun i => ex_bound P (bg i)) (fun i => ex_bound P (kb i)),← swap] at H
  have fld : (∑' r, (P r).toReal * hsNonUnif P (fun i => F r (Zv i)) ρ) =
      expect P (fun r => expect P (fun i => expect P (hit r i))) - m*base := by
    simp_rw [form,mul_sub]
    rw [(ex_sum P (fun r => ex_bound P (fun i => ex_bound P (bh r i)))).tsum_sub
      ((weights P).summable.mul_right _),tsum_mul_right,(weights P).tsum_eq,one_mul]; rfl
  let q := expect P (fun i => expect P (good i))
  have hq : 0 ≤ q := tsum_nonneg fun i => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun j =>
    mul_nonneg ENNReal.toReal_nonneg (by dsimp [good]; split_ifs <;> simp [hk]))
  have source : (tr (avg P (withReg Zv ρ)*avg P (withReg Zv ρ))).re = q := purity P Zv ρ hρ
  rw [fld,S2,neg_neg,source]
  apply le_trans (b := q) (by dsimp [q,base] at *; linarith only [H])
  rcases hq.eq_or_lt with hz | pos
  · simp [← hz]
  · exact (Real.rpow_logb (by norm_num) (by norm_num) pos).ge
