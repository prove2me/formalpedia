-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat.mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:16:45.235941+00:00
-- url     : https://prove2.me/submissions/0cb4a8dc-2c84-4278-8f8e-25f501b88047

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_14.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientLatticeByIsotropicSubmoduleStatement
import Definitions.hex_4e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmoduleStatement
import Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentRealPeriodsBasisStatement
import Definitions.hex_f7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemSpanOfRealCombinationPeriodsStatement
import Definitions.hex_d5.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentComplexOfRealHermitianStatement
import Definitions.hex_bd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermitianOrthogonalProjectionStatement
import Definitions.hex_c9.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRealOrthogonalProjectionOfRealGramStatement
import Definitions.hex_7d.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPosDefFormOnQuotientStatement
import Definitions.hex_26.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsDescendedRingHomOnQuotientStatement
import Definitions.hex_cf.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeQuotientCompatStatement
import Definitions.hex_39.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructure
import Theorems.hex_e4.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_QuotLat_orth_of_set
import Theorems.hex_13.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_QuotLat_span_period
import Theorems.hex_93.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_QuotLat_period_facts
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_7b.hex_2f.Thm_GlobalTheory_T_exists_hermitian_orthogonal_projection
import Theorems.hex_a6.hex_74.Thm_GlobalTheory_T_exists_real_orthogonal_projection_of_real_gram
import Theorems.hex_2e.hex_d7.Thm_GlobalTheory_T_linearIndependent_real_periods_basis
import Theorems.hex_52.hex_be.Thm_GlobalTheory_T_mem_span_of_real_combination_periods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
theorem _root_.solution (R : RiemLat E g Λ) {I : Submodule (𝓞 E) Λ} {k n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (hI : ∀ v, v ∈ I ↔ v ∈ Submodule.span ℤ (Set.range fun i => b (f i))) (hiso : IsIsoSub R.form I)
    {x : Λ} (hx : ∀ v ∈ I, R.form x v = 0) (hs : R.P x ∈ Submodule.span ℂ (R.P '' I)) : x ∈ I := by
  have heI : ∀ i, b (f i) ∈ I := fun i => (hI _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hLI := period_facts R b f hf hI hiso
  obtain ⟨c, hc⟩ := GlobalTheory.T.exists_real_orthogonal_projection_of_real_gram g k R.Hm R.pos _ hLI (GlobalTheory.T.exists_hermitian_orthogonal_projection g k R.Hm R.pos _ hLI) (fun i j => by
    rw [R.im, hiso _ (heI i) _ (heI j)]; simp) (R.P x) (fun j => by rw [R.im, hx _ (heI j)]; simp)
  rw [span_period R hI] at hs
  set s : Fin g → ℂ := ∑ i, (c i : ℂ) • R.P (b (f i)) with hsdef
  have hsm : s ∈ Submodule.span ℂ (Set.range fun i => R.P (b (f i))) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hw : R.P x - s = 0 := by
    by_contra hne
    have h0 : (R.P x - s) ⬝ᵥ R.Hm *ᵥ star (R.P x - s) = 0 :=
      orth_of_set (by rintro _ ⟨j, rfl⟩; exact hc j) _ (Submodule.sub_mem _ hs hsm)
    have := R.pos _ hne
    rw [h0] at this
    simp at this
  exact (hI x).2 (GlobalTheory.T.mem_span_of_real_combination_periods g k n Λ R.P b f (GlobalTheory.T.linearIndependent_real_periods_basis E g Λ R n b) hf x c (sub_eq_zero.1 hw))
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
