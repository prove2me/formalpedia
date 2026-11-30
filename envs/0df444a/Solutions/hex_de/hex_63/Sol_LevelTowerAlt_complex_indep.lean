-- Prove2me | solution 1 for LevelTowerAlt.complex_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:51:02.284343+00:00
-- url     : https://prove2.me/submissions/da0d30e4-8e9c-4d7e-bb68-ab1bf8efa463

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_3f.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestRest
import Definitions.hex_d2.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsotropicQuotientLattice
import Theorems.hex_aa.hex_40.Thm_LevelTowerAlt_im_part_zero
import Theorems.hex_8e.hex_f8.Thm_LevelTowerAlt_real_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
variable {I : Submodule (𝓞 E) Λ}
namespace LevelTowerAlt
theorem _root_.solution (hI : IsIsoSub R.form I) {k : ℕ} {i : Fin k → Λ} (hi : ∀ b, i b ∈ I)
    (hli : LinearIndependent ℤ i) : LinearIndependent ℂ fun b => R.P (i b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : ∀ r : Fin k → ℝ, ∑ b, r b • R.P (i b) ∈ Submodule.span ℝ (R.P '' I) := fun r =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i b, hi b, rfl⟩)
  have h1 : ∑ b, (c b).re • R.P (i b) + Complex.I • ∑ b, (c b).im • R.P (i b) = 0 := by
    rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm, Complex.re_add_im]
  have h2 := im_part_zero R hI (hm fun b => (c b).re) (hm fun b => (c b).im) (by rw [h1, map_zero])
  rw [h2, smul_zero, add_zero] at h1
  have h3 := Fintype.linearIndependent_iff.1 (real_indep R hli)
  exact fun b => Complex.ext (h3 _ h1 b) (h3 _ h2 b)
end LevelTowerAlt
