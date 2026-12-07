-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.integral_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:36:35.790073+00:00
-- url     : https://prove2.me/submissions/8f384357-c827-4185-b414-665de5d919d5

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality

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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftCuspidality
theorem _root_.solution (G : Cq → ℂ) (hG : Continuous G) :
    ∫ c, G c ∂nu = ∫ x in fundamentalSet ℚ, G (pc x) ∂adeleMeasure ℚ :=
  integral_map continuous_pc.aemeasurable hG.aestronglyMeasurable
end GlobalTheory.CompanionTheory.NewformLiftCuspidality
