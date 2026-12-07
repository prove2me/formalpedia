-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussAvg.phase_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:14.157947+00:00
-- url     : https://prove2.me/submissions/1d3b78bb-a812-47d7-9efb-f268e80f9b28

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtension
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_9c.hex_27.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussAvg
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]
namespace GlobalTheory.CompanionTheory.GaussAvg
theorem _root_.solution (κ : F) (ξ u r : E) :
    κ * Algebra.norm F (u + r) - Algebra.trace F E (ξ * (u + r)) =
      (κ * Algebra.norm F u - Algebra.trace F E (ξ * u)) + κ * Algebra.norm F r +
        Algebra.trace F E ((algebraMap F E κ * conj F E u - ξ) * r) := by
  have ht : Algebra.trace F E (u * conj F E r) = Algebra.trace F E (conj F E u * r) := by
    rw [← trace_conj (K := F) (u * conj F E r), map_mul, conj_conj]
  have h2 : Algebra.trace F E ((algebraMap F E κ * conj F E u - ξ) * r) =
      κ * Algebra.trace F E (conj F E u * r) - Algebra.trace F E (ξ * r) := by
    rw [sub_mul, map_sub, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [norm_add, h2, mul_add ξ, map_add, ht]
  ring
end GlobalTheory.CompanionTheory.GaussAvg
