-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Fake.scaledCusp_Nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:05:30.077168+00:00
-- url     : https://prove2.me/submissions/241c6abb-d54f-4d8f-ad65-781bf19817ed

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_relIndex_span_le
import Theorems.hex_ec.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_sqLen_real
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_8c.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Origin_IsPeriodAt_gramLie
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Fake
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Fake
theorem _root_.solution [Nonempty Ψ] (D : ComponentData II Ψ K J Ω E) {I : Submodule ℤ (Fin 2 → ℤ)} (hI0 : I ≠ ⊥)
    (hI : IsIsoSub sympForm I) : ∃ c : ℝ, 1 ≤ c ∧ ∀ l hl z,
      (scaledCusp D l hl).Nz z I = Real.exp (l z) ^ (2 * Fintype.card Ψ) * c := by
  classical
  obtain ⟨v, hvI, hv⟩ := (Submodule.ne_bot_iff I).1 hI0
  have hex : ∃ ρ v, IsNzFamily I ρ v := by
    refine ⟨1, fun _ => v, le_rfl, fun _ => hvI, linearIndependent_unique_iff.2 hv, ?_⟩
    rw [Set.range_const]
    exact (relIndex_span_le hI hvI hv).1
  have key : ∀ (ρ : ℕ) (u : Fin ρ → Fin 2 → ℤ), IsNzFamily I ρ u → ∃ c : ℝ, 1 ≤ c ∧ ∀ l hl z,
      (∏ τ, ((scaledCusp D l hl).gramLie z τ u).det.re) /
        ((Submodule.span ℤ (Set.range u)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) =
      Real.exp (l z) ^ (2 * Fintype.card Ψ) * c := by
    rintro ρ u ⟨h1, h2, h3, -⟩
    obtain rfl : ρ = 1 := le_antisymm (card_le_one hI h2 h3) h1
    have hu := h3.ne_zero 0
    obtain ⟨hi0, hi⟩ := relIndex_span_le hI (h2 0) hu
    have hr : Set.range u = {u 0} := by rw [Set.range_unique]; rfl
    rw [hr]
    set m := (Submodule.span ℤ {u 0}).toAddSubgroup.relIndex I.toAddSubgroup
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hi0
    have hN := sqLen_real (u 0)
    refine ⟨(((D.N - D.j : ℕ) : ℝ) * sqLen (u 0)) ^ Fintype.card Ψ / m, ?_, fun l hl z => ?_⟩
    · rw [one_le_div hm]
      have a1 : (m : ℝ) ≤ sqLen (u 0) := by exact_mod_cast hi
      have a2 : (1 : ℝ) ≤ ((D.N - D.j : ℕ) : ℝ) := by exact_mod_cast codim_pos D
      have a3 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hi0
      have a4 : (sqLen (u 0) : ℝ) ≤ ((D.N - D.j : ℕ) : ℝ) * sqLen (u 0) := by nlinarith
      exact a1.trans (a4.trans (le_self_pow₀ (by linarith) Fintype.card_ne_zero))
    · have hg : ∀ τ, ((scaledCusp D l hl).gramLie z τ u).det.re =
          Real.exp (l z) ^ 2 * (((D.N - D.j : ℕ) : ℝ) * sqLen (u 0)) := by
        intro τ
        rw [Matrix.det_fin_one, hN]
        simp only [CuspData.gramLie, scaledCusp, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_mul, Complex.normSq_ofReal,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      simp only [hg, Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul]
      ring
  obtain ⟨c, hc, h⟩ := key _ _ hex.choose_spec.choose_spec
  exact ⟨c, hc, fun l hl z => by rw [CuspData.Nz, dif_pos hex]; exact h l hl z⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.Fake
