-- Prove2me | Theorems.hex_00.hex_51.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_archLift_translate
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.archLift_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:46.259752+00:00
-- url     : https://prove2.me/theorems/00519a09-347f-5bdb-a960-43149f8bfae5
-- title:
--   Newform Lift Decay: arch Lift translate
-- statement:
--   The Newform Lift Decay construction uses the arch Lift translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L109-L122

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
open UpperHalfPlane

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.archLift_translate (k : ℤ) (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) (hD : 0 < g.det.val) (z : ℍ) :
    archLift k f (g * borelGL z) =
      (Real.sqrt (g.det.val * z.im) : ℂ) ^ k * (f ∣[k] g) z * ((g.det.val : ℂ) ^ (1 - k)) := by sorry
