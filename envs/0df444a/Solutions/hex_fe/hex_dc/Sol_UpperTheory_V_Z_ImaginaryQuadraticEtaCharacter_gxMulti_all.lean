-- Prove2me | solution 1 for UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxMulti_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:04:22.068687+00:00
-- url     : https://prove2.me/submissions/c97789fb-5e84-48e9-a497-39c989cd29fd

import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Definitions.hex_03.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxMulti
import Theorems.hex_69.hex_3f.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxMulti_zero
import Theorems.hex_53.hex_b8.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_gxMulti_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal ENNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option linter.unusedSectionVars false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
theorem _root_.solution (hB : GxBlock) {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) :
    ∀ r, GxMulti F W ψ r
  | 0 => gxMulti_zero ψ
  | r + 1 => gxMulti_succ hB hψ hψ1 (solution hB hψ hψ1 r)
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
