-- Prove2me | solution 1 for GlobalTheory.Harm.exists_short_harmL_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:14:39.047871+00:00
-- url     : https://prove2.me/submissions/f255d9d2-0d10-44ee-b313-5c3f2f3779d0

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_b8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyFewColumnsLinear
import Definitions.hex_07.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogShortFamilyNumbersLe
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodular
import Theorems.hex_d6.hex_a2.Thm_GlobalTheory_Harm_mem_iff_herm_of_unimod
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_Harm_injective_embF_inPsi
import Theorems.hex_0d.hex_30.Thm_GlobalTheory_Harm_sum_norm_coeff_eq_l1Norm
import Theorems.hex_61.hex_9b.Thm_GlobalTheory_Harm_log_le_of_le_of_log_le
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_11.hex_88.Thm_GlobalTheory_Harm_map_minorProd
import Theorems.hex_c9.hex_c3.Thm_GlobalTheory_Harm_one_le_add_of_one_le_typeDegree
import Theorems.hex_6b.hex_cc.Thm_GlobalTheory_Harm_one_le_fdeg
import Theorems.hex_7f.hex_75.Thm_GlobalTheory_Harm_one_le_rdE
import Theorems.hex_01.hex_e2.Thm_GlobalTheory_Harm_short_harmonic_family_few_columns
import Theorems.hex_6c.hex_7c.Thm_GlobalTheory_Harm_theta_letter_dictionary
import Theorems.hex_27.hex_be.Thm_GlobalTheory_MvPoly_l1Norm_nonneg
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_9e.hex_9f.Thm_GlobalTheory_log_shortFamilyNumbers_le
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.Harm
open MvPolynomial
namespace GlobalTheory.Harm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (n : ℕ) (Λ : GenLat E n), Λ.Unimod → Λ.La.FG → Dw.p + Dw.q ≤ n → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (L : ℝ), 2 ≤ L → Real.log (FD.rdE E) ≤ 2 * L → Real.log (FD.fdeg E) ≤ 2 * L → Real.log (1 + DF Dw a) ≤ 2 * L → Real.log n ≤ L → ∃ S : Finset (MvPolynomial (LtN Dw n) c.F), (∀ Q ∈ S, Q ∈ harmL c Λ a ∧ ∀ σ' : c.F →+* ℂ, Real.log (∑ m ∈ Q.support, ‖σ' (Q.coeff m)‖) ≤ 140 * (Dw.p + Dw.q : ℕ) * L * DF Dw a) ∧ (∀ P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)), P ∈ Submodule.span c.F (S : Set (MvPolynomial (LtN Dw n) c.F))) ∧ S.card ≤ ((2 * (Dw.p + Dw.q) + 1) * DF Dw a + 1) ^ (2 * FD.fdeg E * n * (2 * Dw.p + Dw.q)) := by
  intro E _ _ _ H Dw l c n Λ hU hfg hn a L hL hrd hf hDF hnL
  classical
  let _ : Fintype {τ : E →+* ℂ // InPsi H τ} := Fintype.ofFinite _
  obtain ⟨e, hsym, hHH⟩ := theta_letter_dictionary E H Dw l c n
  have hint : ∀ x ∈ Λ.La, ∀ y ∈ Λ.La, IsIntegral ℤ (FD.herm 1 x y) := fun x hx =>
    (mem_iff_herm_of_unimod hU x).1 hx
  have hdual : ∀ x, (∀ y ∈ Λ.La, IsIntegral ℤ (FD.herm 1 x y)) → x ∈ Λ.La := fun x hx =>
    (mem_iff_herm_of_unimod hU x).2 hx
  have hre : ∀ M : MvPolynomial (GlobalTheory.Harm.Var {τ : E →+* ℂ // InPsi H τ} Dw.p Dw.q (Fin n)) c.F,
      rename e (rename e.symm M) = M := fun M => by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  have hre' : ∀ P : MvPolynomial (LtN Dw n) c.F, rename e.symm (rename e P) = P := fun P => by
    rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
  rcases hHH a with hzero | ⟨k, k', hdeg, hiff⟩
  · refine ⟨∅, by simp, fun P hP => ?_, by simp⟩
    rw [hzero P hP]
    exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos (DF Dw a) with h0 | hpos
  ·
    have hconst : ∀ P, P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H)
        (fun τ i => a (τ, i)) → P = C (P.coeff 0) := by
      intro P hP
      have h1 := isHomogeneous_of_mem_rowHighest ((hiff P).1 hP)
      rw [hdeg, h0] at h1
      have h2 : (rename e P).totalDegree = 0 := Nat.le_zero.1 h1.totalDegree_le
      have h3 : P.totalDegree = 0 := by
        have := totalDegree_rename_le e.symm (rename e P)
        rw [hre', h2] at this
        exact Nat.le_zero.1 this
      exact totalDegree_eq_zero_iff_eq_C.1 h3
    by_cases h1 : (1 : MvPolynomial (LtN Dw n) c.F) ∈
        HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i))
    · refine ⟨{1}, fun Q hQ => ?_, fun P hP => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hQ
        subst hQ
        refine ⟨⟨h1, Subring.one_mem _⟩, fun σ' => ?_⟩
        simp [h0]
      · rw [hconst P hP, ← mul_one (C (P.coeff 0)), ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · simp [h0]
    · refine ⟨∅, by simp, fun P hP => ?_, by simp⟩
      by_cases hr : P.coeff 0 = 0
      · rw [hconst P hP, hr, C_0]
        exact Submodule.zero_mem _
      · exfalso
        apply h1
        have hmem := (hiff P).1 hP
        rw [hconst P hP, rename_C] at hmem
        have h1' : (1 : MvPolynomial (GlobalTheory.Harm.Var {τ : E →+* ℂ // InPsi H τ} Dw.p Dw.q (Fin n)) c.F)
            = C ((P.coeff 0)⁻¹ * P.coeff 0) := by
          rw [inv_mul_cancel₀ hr, C_1]
        rw [hiff, map_one, h1', C_mul, ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ hmem

  have ha1 : 1 ≤ typeDegree k k' := by rw [hdeg]; exact hpos
  obtain ⟨S0, hHa, hspan, hnorm, hcard⟩ := short_harmonic_family_few_columns E n Λ.La hfg hint
    hdual Dw.p Dw.q hn {τ : E →+* ℂ // InPsi H τ} k k' ha1
  have hinj := injective_embF_inPsi (H := H) c
  have hsp := hspan c.F (fun t => embF c t.1) hinj
  refine ⟨S0.image fun s => rename e.symm (minorProd k k' (fun t a kk => embF c t.1 (s.1 a kk))
    fun t b kk => embF c t.1 (FD.cc (s.2 b kk))), fun Q hQ => ?_, fun P hP => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hQ
    have hM : minorProd k k' (fun t a kk => embF c t.1 (s.1 a kk))
        (fun t b kk => embF c t.1 (FD.cc (s.2 b kk))) ∈ rowHighest c.F k k' := by
      rw [← hsp]
      exact Submodule.subset_span ⟨s, Finset.mem_coe.2 hs, rfl⟩
    have hS : minorProd k k' (fun t a kk => embF c t.1 (s.1 a kk))
        (fun t b kk => embF c t.1 (FD.cc (s.2 b kk))) ∈
        GlobalTheory.Harm.symO Dw.p Dw.q (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La := by
      have := hHa c.F (fun t => embF c t.1) s hs
      unfold GlobalTheory.Harm.Ha at this
      exact (Subalgebra.mem_toSubmodule _).1 (Submodule.mem_inf.1 this).2
    refine ⟨⟨(hiff _).2 (by rw [hre]; exact hM), (hsym Λ _).2 (by rw [hre]; exact hS)⟩,
      fun σ' => ?_⟩
    rw [sum_norm_coeff_eq_l1Norm e σ', hre, map_minorProd]
    have hb := hnorm (fun t => σ'.comp (embF c t.1)) s hs
    refine log_le_of_le_of_log_le (MvPoly.l1Norm_nonneg _) hb ?_ ?_
    · rw [hdeg]
      exact log_shortFamilyNumbers_le (Dw.p + Dw.q) n (DF Dw a) (FD.fdeg E) (FD.rdE E) L
        (one_le_add_of_one_le_typeDegree ha1) hn hpos one_le_fdeg one_le_rdE hL hrd hf hDF hnL
    · have hL0 : (0 : ℝ) ≤ L := by linarith
      positivity
  · have h1 : rename e P ∈ Submodule.span c.F ((fun s : (Fin Dw.p → Fin n → E) ×
        (Fin Dw.q → Fin n → E) => minorProd k k' (fun t a kk => embF c t.1 (s.1 a kk))
          fun t b kk => embF c t.1 (FD.cc (s.2 b kk))) '' ↑S0) := by
      rw [hsp]
      exact (hiff P).1 hP
    have h2 := Submodule.mem_map_of_mem
      (f := (rename (R := c.F) (⇑e.symm)).toLinearMap) h1
    rw [Submodule.map_span, ← Set.image_comp] at h2
    rw [Finset.coe_image]
    convert h2 using 1
    all_goals first
      | exact (hre' P).symm
      | simp
  · calc _ ≤ S0.card := Finset.card_image_le
      _ ≤ _ := by rw [← hdeg]; exact hcard
end GlobalTheory.Harm
