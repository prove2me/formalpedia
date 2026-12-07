-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.ech_pc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:34:10.15202+00:00
-- url     : https://prove2.me/submissions/e7e6b762-9858-4e6c-8522-14e01711b029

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
theorem _root_.solution (α : ℚ) (x : 𝔸[ℚ]) : ech α (pc x) = adelicChar ℚ (algebraMap ℚ 𝔸[ℚ] α * x) :=
  desc_pc (f := fun x => adelicChar ℚ (algebraMap ℚ 𝔸[ℚ] α * x)) (char_periodic α) x
end GlobalTheory.CompanionTheory.NewformLiftCuspidality
