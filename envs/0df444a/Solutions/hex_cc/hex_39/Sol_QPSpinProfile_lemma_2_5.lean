-- Prove2me | solution 1 for QPSpinProfile.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:03:00.722495+00:00
-- url     : https://prove2.me/submissions/0ed1f5eb-c74c-422b-a30b-9d8bc2f0b0f6

import Mathlib
import Definitions.hex_e7.hex_54.Def_QPSpinProfile_PauliString
import Definitions.hex_58.hex_f8.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.hex_9f.hex_3c.Def_QPSpinProfile_Hhit
import Theorems.hex_bc.hex_88.Thm_TroppMatrixConcentration_ch4_hermitian_series

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Pauli

open Matrix QPSpinProfile

theorem pm_herm (a : Fin 4) (x y : Fin 2) : star (pauliMat a y x) = pauliMat a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauliMat]

theorem pm_sq (a : Fin 4) (x z : Fin 2) :
    ∑ y, pauliMat a x y * pauliMat a y z = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [pauliMat, Fin.sum_univ_two, Matrix.one_apply]

theorem mat_herm {n p : ℕ} (P : PauliString n p) : P.mat.IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, PauliString.mat, of_apply]
  rw [star_prod]
  exact Finset.prod_congr rfl fun i _ => pm_herm _ _ _

theorem mat_sq {n p : ℕ} (P : PauliString n p) : P.mat * P.mat = 1 := by
  ext x z
  simp only [mul_apply, PauliString.mat, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (P.1 i) (x i) b * pauliMat (P.1 i) b (z i))]
  simp only [pm_sq]
  rw [Finset.prod_boole, one_apply]
  simp [funext_iff]

theorem card_supp_eq {n p : ℕ} (I : Finset (Fin n)) :
    (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card ≤ 3 ^ I.card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun P : PauliString n p => P.supp = I))
    (t := (Fintype.piFinset (fun _ : I => (Finset.univ.erase (0 : Fin 4)))))
    (f := fun P i => P.1 i.1) (by
      intro P hP
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      intro i
      have hi : i.1 ∈ P.supp := hP.symm ▸ i.2
      simpa [PauliString.supp] using hi) (by
      intro P hP Q hQ hPQ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact congrFun hPQ ⟨i, hi⟩
      · have h1 : i ∉ P.supp := hP.symm ▸ hi
        have h2 : i ∉ Q.supp := hQ.symm ▸ hi
        simp [PauliString.supp] at h1 h2
        rw [h1, h2])
  refine h.trans ?_
  simp [Fintype.card_piFinset]

theorem supp_card {n p : ℕ} (P : PauliString n p) : P.supp.card = p := P.2

end QPSpinProfile.Dev.Pauli
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.L25

open Matrix MeasureTheory ProbabilityTheory QPSpinProfile TroppMatrixConcentration
open QPSpinProfile.Dev.Pauli
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section general

variable {d : Type} [Fintype d] [DecidableEq d]

theorem spec_finite (M : Matrix d d ℂ) : (spectrum ℝ M).Finite := by
  have h : (spectrum ℂ M).Finite := M.finite_spectrum
  have : spectrum ℝ M = (algebraMap ℝ ℂ) ⁻¹' spectrum ℂ M := (spectrum.preimage_algebraMap ℂ).symm
  rw [this]
  exact h.preimage (Complex.ofReal_injective.injOn)

theorem le_iff_lmax [Nonempty d] (M : Matrix d d ℂ) (hM : M.IsHermitian) (r : ℝ) :
    M ≤ algebraMap ℝ (Matrix d d ℂ) r ↔ TroppMatrixConcentration.lambdaMax M ≤ r := by
  have hs : IsSelfAdjoint M := hM
  have hne : (spectrum ℝ M).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty M hs
  rw [le_algebraMap_iff_spectrum_le (ha := hs)]
  unfold TroppMatrixConcentration.lambdaMax
  rw [csSup_le_iff (spec_finite M).bddAbove hne]

theorem le_lmax [Nonempty d] (M : Matrix d d ℂ) (x : ℝ) (hx : x ∈ spectrum ℝ M) :
    x ≤ TroppMatrixConcentration.lambdaMax M :=
  le_csSup (spec_finite M).bddAbove hx

theorem lmax_lip [Nonempty d] (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TroppMatrixConcentration.lambdaMax A ≤ TroppMatrixConcentration.lambdaMax B + ‖A - B‖ := by
  rw [← le_iff_lmax A hA, map_add]
  have h1 : B ≤ algebraMap ℝ (Matrix d d ℂ) (TroppMatrixConcentration.lambdaMax B) :=
    (le_iff_lmax B hB _).2 le_rfl
  have h2 : A - B ≤ algebraMap ℝ (Matrix d d ℂ) ‖A - B‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (hA.sub hB)
  have := add_le_add h1 h2
  rwa [add_sub_cancel] at this

theorem opNormInf_le (H : Matrix d d ℂ) : DeFinettiSDP.Hierarchy.opNormInf H ≤ ‖H‖ := by
  unfold DeFinettiSDP.Hierarchy.opNormInf
  rw [Real.sqrt_le_left (norm_nonneg _)]
  refine Real.iSup_le (fun i => ?_) (sq_nonneg _)
  haveI : Nonempty d := ⟨i⟩
  have hmem := (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues_mem_spectrum_real i
  have h := spectrum.norm_le_norm_of_mem hmem
  refine (le_abs_self _).trans (h.trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

end general

section main

variable (n p m : ℕ)

abbrev Adm := {J : Finset (Fin n) // J ∈ admissible n m}
abbrev Idx := Qubits n × (Adm n m × Bool)

noncomputable def cst : ℝ := (Real.sqrt (n.choose p : ℝ))⁻¹

def sgn (b : Bool) : ℝ := if b then 1 else -1

noncomputable def coef (P : PauliString n p) (k : Adm n m × Bool) : ℝ :=
  if P.supp ⊆ k.1.1 then 0 else sgn k.2 * cst n p

noncomputable def Ab (P : PauliString n p) : Matrix (Idx n m) (Idx n m) ℂ :=
  blockDiagonal (fun k => ((coef n p m P k : ℝ) : ℂ) • P.mat)

theorem Ab_herm (P : PauliString n p) : (Ab n p m P).IsHermitian := by
  unfold Ab Matrix.IsHermitian
  rw [blockDiagonal_conjTranspose]
  congr 1
  funext k
  rw [conjTranspose_smul, (mat_herm P).eq]
  simp

noncomputable def cnt (J : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J)).card

theorem coef_sq (P : PauliString n p) (k : Adm n m × Bool) :
    coef n p m P k * coef n p m P k = if ¬ P.supp ⊆ k.1.1 then cst n p ^ 2 else 0 := by
  unfold coef sgn
  by_cases h : P.supp ⊆ k.1.1
  · simp [h]
  · cases k.2 <;> simp [h, sq]

theorem sum_sq : ∑ P : PauliString n p, (Ab n p m P) ^ 2
    = diagonal (fun x : Idx n m => (((cnt n p x.2.1.1 : ℝ) * cst n p ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ P : PauliString n p, (Ab n p m P) ^ 2 =
      blockDiagonal (fun k => (((coef n p m P k * coef n p m P k : ℝ)) : ℂ) •
        (1 : Matrix (Qubits n) (Qubits n) ℂ)) := by
    intro P
    rw [sq]
    unfold Ab
    rw [← blockDiagonal_mul]
    congr 1
    funext k
    rw [smul_mul_smul_comm, mat_sq]
    push_cast
    rfl
  simp only [h1]
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [Matrix.sum_apply]
  simp only [blockDiagonal_apply, diagonal_apply, Prod.mk.injEq]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true, and_true, Matrix.smul_apply, one_apply]
    by_cases hab : a = b
    · simp only [hab, if_true, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [coef_sq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    · simp [hab]
  · simp [hkl]

theorem cnt_le (hp : 1 ≤ p) (J : Finset (Fin n)) (hJ : J ∈ admissible n m) (hn : 1 ≤ n) :
    (cnt n p J : ℝ) * n ≤ 3 ^ p * p * m * n.choose p := by
  classical
  have hm : (Finset.univ \ J).card ≤ m := by
    simpa [admissible] using hJ
  have h1 : cnt n p J ≤ ∑ s ∈ Finset.univ \ J, ∑ I ∈ (Finset.univ.powersetCard p).filter (fun I => s ∈ I),
      (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card := by
    have hsub : Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J) ⊆
        (Finset.univ \ J).biUnion (fun s => ((Finset.univ.powersetCard p).filter (fun I => s ∈ I)).biUnion
          (fun I => Finset.univ.filter (fun P : PauliString n p => P.supp = I))) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨s, hsP, hsJ⟩ := Finset.not_subset.1 hP.2
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨s, hsJ, P.supp, ⟨⟨Finset.subset_univ _, supp_card P⟩, hsP⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
  have h2 : ∀ s : Fin n, ((Finset.univ.powersetCard p).filter (fun I : Finset (Fin n) => s ∈ I)).card
      ≤ (n - 1).choose (p - 1) := by
    intro s
    have h := Finset.card_le_card_of_injOn
      (s := (Finset.univ.powersetCard p).filter (fun I : Finset (Fin n) => s ∈ I))
      (t := (Finset.univ.erase s).powersetCard (p - 1))
      (f := fun I => I.erase s) (by
        intro I hI
        simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hI
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem hI.2, hI.1.2]) (by
        intro I hI K hK hIK
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hI hK
        have := congrArg (insert s) hIK
        simpa [Finset.insert_erase hI.2, Finset.insert_erase hK.2] using this)
    simpa using h
  have h3 : cnt n p J ≤ m * ((n - 1).choose (p - 1) * 3 ^ p) := by
    refine h1.trans ?_
    have : ∀ s ∈ Finset.univ \ J, (∑ I ∈ (Finset.univ.powersetCard p).filter (fun I => s ∈ I),
        (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card)
        ≤ (n - 1).choose (p - 1) * 3 ^ p := by
      intro s _
      refine (Finset.sum_le_card_nsmul _ _ (3 ^ p) ?_).trans ?_
      · intro I hI
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        exact hI.1.2 ▸ card_supp_eq I
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (h2 s)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hm
  have h4 : n * (n - 1).choose (p - 1) = n.choose p * p := by
    have := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hp] at this
  have h5 : cnt n p J * n ≤ 3 ^ p * p * m * n.choose p := by
    refine (Nat.mul_le_mul_right n h3).trans (le_of_eq ?_)
    calc m * ((n - 1).choose (p - 1) * 3 ^ p) * n
        = m * 3 ^ p * (n * (n - 1).choose (p - 1)) := by ring
      _ = _ := by rw [h4]; ring
  exact_mod_cast h5

noncomputable def Yb (g : PauliString n p → ℝ) : Matrix (Idx n m) (Idx n m) ℂ :=
  ∑ P, g P • Ab n p m P

theorem Yb_eq (g : PauliString n p → ℝ) :
    Yb n p m g = blockDiagonal (fun k => ∑ P, g P • (((coef n p m P k : ℝ) : ℂ) • P.mat)) := by
  unfold Yb Ab
  ext ⟨a, k⟩ ⟨b, l⟩
  by_cases h : k = l
  · subst h
    simp [Matrix.sum_apply, blockDiagonal_apply]
  · simp [Matrix.sum_apply, blockDiagonal_apply, h]

theorem block_eq (g : PauliString n p → ℝ) (J : Adm n m) (b : Bool) :
    (∑ P, g P • (((coef n p m P (J, b) : ℝ) : ℂ) • P.mat)) = (sgn b) • Hhit n p J.1 g := by
  have hH : Hhit n p J.1 g = (((cst n p : ℝ)) : ℂ) •
      ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J.1), ((g P : ℝ) : ℂ) • P.mat := by
    unfold Hhit hamiltonian Hsub cst
    rw [← smul_sub]
    congr 1
    rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not]
  rw [hH, Finset.sum_filter, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold coef
  by_cases h : P.supp ⊆ J.1
  · simp [h]
  · simp only [h, if_false, not_false_eq_true, if_true]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring

theorem Yb_herm (g : PauliString n p → ℝ) : (Yb n p m g).IsHermitian := by
  unfold Yb Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [conjTranspose_smul, (Ab_herm n p m P).eq]
  simp

theorem Hhit_herm (g : PauliString n p → ℝ) (J : Finset (Fin n)) : (Hhit n p J g).IsHermitian := by
  have h : ∀ s : Finset (PauliString n p),
      (∑ P ∈ s, ((g P : ℝ) : ℂ) • P.mat).IsHermitian := by
    intro s
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [conjTranspose_smul, (mat_herm P).eq]
    simp
  have h2 : ∀ (c : ℝ) (M : Matrix (Qubits n) (Qubits n) ℂ), M.IsHermitian →
      ((c : ℂ) • M).IsHermitian := by
    intro c M hM
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hM.eq]
    simp
  unfold Hhit hamiltonian Hsub
  exact (h2 _ _ (h _)).sub (h2 _ _ (h _))

end main

section final

variable (n p m : ℕ)

instance : Nonempty (Adm n m) := ⟨⟨Finset.univ, by simp [admissible]⟩⟩

noncomputable def dd : ℕ := Fintype.card (Idx n m)

noncomputable def eqv : Idx n m ≃ Fin (dd n m) := Fintype.equivFin _

instance : NeZero (dd n m) := ⟨by unfold dd; exact Fintype.card_ne_zero⟩

noncomputable def Yd (g : PauliString n p → ℝ) : Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
  (Yb n p m g).submatrix (eqv n m).symm (eqv n m).symm

theorem Yd_herm (g : PauliString n p → ℝ) : (Yd n p m g).IsHermitian :=
  (Yb_herm n p m g).submatrix _

theorem opN_le (g : PauliString n p → ℝ) (J : Adm n m) :
    DeFinettiSDP.Hierarchy.opNormInf (Hhit n p J.1 g)
      ≤ TroppMatrixConcentration.lambdaMax (Yd n p m g) := by
  set r := TroppMatrixConcentration.lambdaMax (Yd n p m g) with hr
  have hY : Yd n p m g ≤ algebraMap ℝ _ r := (le_iff_lmax _ (Yd_herm n p m g) r).2 le_rfl
  rw [Matrix.le_iff] at hY
  have key : ∀ b : Bool, (sgn b) • Hhit n p J.1 g ≤ algebraMap ℝ _ r := by
    intro b
    rw [Matrix.le_iff]
    have h := hY.submatrix (fun a : Qubits n => eqv n m (a, (J, b)))
    have heq : (algebraMap ℝ (Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ) r - Yd n p m g).submatrix
        (fun a : Qubits n => eqv n m (a, (J, b))) (fun a : Qubits n => eqv n m (a, (J, b)))
        = algebraMap ℝ (Matrix (Qubits n) (Qubits n) ℂ) r - (sgn b) • Hhit n p J.1 g := by
      rw [← block_eq n p m g J b]
      ext x y
      simp only [submatrix_apply, Matrix.sub_apply, Yd, Equiv.symm_apply_apply, Yb_eq,
        blockDiagonal_apply, if_true, algebraMap_matrix_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, and_true]
    rwa [heq] at h
  have hH := Hhit_herm n p g J.1
  have h1 := key true
  have h2 := key false
  simp only [sgn, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul] at h1 h2
  rw [le_iff_lmax _ hH] at h1
  rw [le_iff_lmax _ hH.neg] at h2
  refine (opNormInf_le _).trans ?_
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := Hhit n p J.1 g) hH with h | h
  · exact (le_lmax _ _ h).trans h1
  · have : ‖Hhit n p J.1 g‖ ∈ spectrum ℝ (-Hhit n p J.1 g) := by
      rw [← spectrum.neg_eq]
      simpa using h
    exact (le_lmax _ _ this).trans h2

theorem lmax_nonneg (g : PauliString n p → ℝ) :
    0 ≤ TroppMatrixConcentration.lambdaMax (Yd n p m g) := by
  have J : Adm n m := Classical.arbitrary _
  exact (Real.sqrt_nonneg _).trans (opN_le n p m g J)

theorem lmax_integrable :
    Integrable (fun g => TroppMatrixConcentration.lambdaMax (Yd n p m g)) (gaussMeasure n p) := by
  let A : PauliString n p → Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
    fun P => (Ab n p m P).submatrix (eqv n m).symm (eqv n m).symm
  have hY : ∀ g, Yd n p m g = ∑ P, g P • A P := by
    intro g
    ext x y
    simp [Yd, Yb, A, Matrix.sum_apply]
  have hcont : Continuous (fun g => Yd n p m g) := by
    simp only [hY]
    exact continuous_finsetSum _ fun P _ => (continuous_apply P).smul continuous_const
  have hlm : Continuous (fun g => TroppMatrixConcentration.lambdaMax (Yd n p m g)) := by
    rw [continuous_iff_continuousAt]
    intro g0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun g => ‖Yd n p m g - Yd n p m g0‖) (nhds g0) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hcont.tendsto g0)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h0
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have a := lmax_lip _ _ (Yd_herm n p m g) (Yd_herm n p m g0)
    have b := lmax_lip _ _ (Yd_herm n p m g0) (Yd_herm n p m g)
    rw [norm_sub_rev] at b
    constructor <;> linarith
  have hint : Integrable (fun g : PauliString n p → ℝ => ∑ P, |g P| * ‖A P‖) (gaussMeasure n p) := by
    refine integrable_finsetSum _ fun P _ => Integrable.mul_const ?_ _
    have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    have := (measurePreserving_eval (fun _ : PauliString n p => gaussianReal 0 1) P).integrable_comp_of_integrable h1
    exact this.abs
  refine hint.mono' hlm.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lmax_nonneg n p m g)]
  have h1 : TroppMatrixConcentration.lambdaMax (Yd n p m g) ≤ ‖Yd n p m g‖ := by
    rw [← le_iff_lmax _ (Yd_herm n p m g)]
    exact IsSelfAdjoint.le_algebraMap_norm_self (Yd_herm n p m g)
  refine h1.trans ?_
  rw [hY]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

theorem expect_le (hp : 2 ≤ p) (hpn : p ≤ n) :
    ∫ g, TroppMatrixConcentration.lambdaMax (Yd n p m g) ∂(gaussMeasure n p)
      ≤ 3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m) := by
  have hn : 1 ≤ n := by omega
  haveI : IsProbabilityMeasure (gaussMeasure n p) := by unfold gaussMeasure; infer_instance
  let σ := (Fintype.equivFin (PauliString n p)).symm
  let A : Fin (Fintype.card (PauliString n p)) → Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
    fun k => (Ab n p m (σ k)).submatrix (eqv n m).symm (eqv n m).symm
  have hA : ∀ k, (A k).IsHermitian := fun k => (Ab_herm n p m _).submatrix _
  let gg : Fin (Fintype.card (PauliString n p)) → (PauliString n p → ℝ) → ℝ := fun k ω => ω (σ k)
  have hmeas : ∀ k, Measurable (gg k) := fun k => measurable_pi_apply _
  have hindep : iIndepFun gg (gaussMeasure n p) := by
    have h : iIndepFun (fun (P : PauliString n p) (ω : PauliString n p → ℝ) => ω P)
        (gaussMeasure n p) :=
      iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
    exact h.precomp σ.injective
  have hlaw : (∀ k, standardGaussianLaw (gaussMeasure n p) (gg k)) ∨
      (∀ k, rademacherLaw (gaussMeasure n p) (gg k)) := by
    left
    intro k
    exact (measurePreserving_eval (fun _ : PauliString n p => gaussianReal 0 1) (σ k)).map_eq
  have H := ch4_hermitian_series (gaussMeasure n p) A hA gg hmeas hindep hlaw
  dsimp only at H
  have hY : ∀ ω, ∑ k, gg k ω • A k = Yd n p m ω := by
    intro ω
    ext x y
    simp only [Yd, Yb, A, gg, Matrix.sum_apply, submatrix_apply, Matrix.smul_apply]
    exact Equiv.sum_comp σ (fun P => ω P • Ab n p m P ((eqv n m).symm x) ((eqv n m).symm y))
  simp only [hY] at H
  obtain ⟨hv, hE, -⟩ := H
  refine hE.trans ?_
  rw [hv]
  set v := TroppMatrixConcentration.spectralNorm (∑ k, A k ^ 2) with hvdef
  have hsum : ∑ k, A k ^ 2 = diagonal (fun x : Fin (dd n m) =>
      (((cnt n p ((eqv n m).symm x).2.1.1 : ℝ) * cst n p ^ 2 : ℝ) : ℂ)) := by
    have h1 : ∑ k, A k ^ 2 = (∑ P : PauliString n p, (Ab n p m P) ^ 2).submatrix
        (eqv n m).symm (eqv n m).symm := by
      have h2 : ∀ k, A k ^ 2 = ((Ab n p m (σ k)) ^ 2).submatrix (eqv n m).symm (eqv n m).symm := by
        intro k
        simp only [A, sq]
        rw [submatrix_mul_equiv]
      simp only [h2]
      ext x y
      simp only [Matrix.sum_apply, submatrix_apply]
      exact Equiv.sum_comp σ (fun P => (Ab n p m P ^ 2) ((eqv n m).symm x) ((eqv n m).symm y))
    rw [h1, sum_sq, submatrix_diagonal_equiv]
    rfl
  have hv0 : 0 ≤ v := norm_nonneg _
  have hvle : v ≤ 3 ^ p * p * m / n := by
    rw [hvdef, hsum]
    unfold TroppMatrixConcentration.spectralNorm
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have hc := cnt_le n p m (by omega) ((eqv n m).symm x).2.1.1 ((eqv n m).symm x).2.1.2 hn
    have hch : (0 : ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
    have hcst : cst n p ^ 2 = (n.choose p : ℝ)⁻¹ := by
      unfold cst
      rw [inv_pow, Real.sq_sqrt hch.le]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hcst, ← div_eq_mul_inv,
      div_le_div_iff₀ hch (by exact_mod_cast hn)]
    exact hc
  have hd : Real.log (dd n m) ≤ 3 * n := by
    have h1 : dd n m ≤ 2 ^ (2 * n + 1) := by
      unfold dd
      have hadm : Fintype.card (Adm n m) ≤ 2 ^ n := by
        refine (Fintype.card_subtype_le _).trans ?_
        simp
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      calc 2 ^ n * (Fintype.card (Adm n m) * 2) ≤ 2 ^ n * (2 ^ n * 2) := by gcongr
        _ = 2 ^ (2 * n + 1) := by ring
    have hpos : (0 : ℝ) < dd n m := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h2 : Real.log (dd n m) ≤ Real.log ((2 : ℝ) ^ (2 * n + 1)) :=
      Real.log_le_log hpos (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    refine h2.trans ?_
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hld : 0 ≤ Real.log (dd n m) := Real.log_natCast_nonneg _
  have hfin : 2 * v * Real.log (dd n m) ≤ (3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2 = 9 * (3 ^ p * p * m) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm p 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [h3]
    have h4 : 2 * v * Real.log (dd n m) ≤ 2 * (3 ^ p * p * m / n) * (3 * n) := by
      gcongr
    refine h4.trans ?_
    have : 2 * (3 ^ p * p * m / n : ℝ) * (3 * n) = 6 * (3 ^ p * p * m) := by
      field_simp
      ring
    rw [this]
    have : (0 : ℝ) ≤ 3 ^ p * p * m := by positivity
    linarith
  calc Real.sqrt (2 * v * Real.log (dd n m))
      ≤ Real.sqrt ((3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = _ := Real.sqrt_sq (by positivity)

end final

end QPSpinProfile.Dev.L25

namespace QPSpinProfile

open MeasureTheory

theorem chk_lemma_2_5 : ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ), 2 ≤ p → p ≤ n → m ≤ n - p →
      ∫⁻ g, (admissible n m).sup
          (fun J => ENNReal.ofReal (DeFinettiSDP.Hierarchy.opNormInf (Hhit n p J g)))
        ∂(gaussMeasure n p)
        ≤ ENNReal.ofReal (C * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) := by
  refine ⟨3, by norm_num, fun n p m hp hpn _ => ?_⟩
  calc ∫⁻ g, (admissible n m).sup
          (fun J => ENNReal.ofReal (DeFinettiSDP.Hierarchy.opNormInf (Hhit n p J g)))
        ∂(gaussMeasure n p)
      ≤ ∫⁻ g, ENNReal.ofReal (TroppMatrixConcentration.lambdaMax (Dev.L25.Yd n p m g))
          ∂(gaussMeasure n p) := by
        refine lintegral_mono fun g => Finset.sup_le fun J hJ => ?_
        exact ENNReal.ofReal_le_ofReal (Dev.L25.opN_le n p m g ⟨J, hJ⟩)
    _ = ENNReal.ofReal (∫ g, TroppMatrixConcentration.lambdaMax (Dev.L25.Yd n p m g)
          ∂(gaussMeasure n p)) :=
        (ofReal_integral_eq_lintegral_ofReal (Dev.L25.lmax_integrable n p m)
          (Filter.Eventually.of_forall (Dev.L25.lmax_nonneg n p m))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Dev.L25.expect_le n p m hp hpn)

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_5 := @QPSpinProfile.chk_lemma_2_5
