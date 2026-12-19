-- Prove2me | solution 1 for UpperTheory.V.Z.Gam.ldMulti_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T06:06:08.588848+00:00
-- url     : https://prove2.me/submissions/1b97d5ff-fdf9-41ba-8a9f-e7301fdb993e

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
import Definitions.hex_0c.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdMulti
import Theorems.hex_88.hex_90.Thm_UpperTheory_V_Z_Gam_ldMulti_zero
import Theorems.hex_54.hex_e2.Thm_UpperTheory_V_Z_Gam_ldMulti_succ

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
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Gam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.V.Z.Gam
theorem _root_.solution (hB : LdBlock) {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) :
    ∀ r, LdMulti F W ψ r
  | 0 => ldMulti_zero ψ
  | r + 1 => ldMulti_succ hB hψ hψ1 (solution hB hψ hψ1 r)
end UpperTheory.V.Z.Gam
