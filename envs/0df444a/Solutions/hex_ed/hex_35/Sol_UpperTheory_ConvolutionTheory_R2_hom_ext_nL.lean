-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.hom_ext_nL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:57:04.76649+00:00
-- url     : https://prove2.me/submissions/dd7170a3-a7af-4d7d-8ccd-457bb26a5a4d

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_67.hex_eb.Thm_UpperTheory_ConvolutionTheory_R2_eq_top_of_nU_nL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution {M : Type*} [Monoid M] {Φ Ψ : G1 F →* M} (hn : ∀ b, Φ (nU b) = Ψ (nU b)) (hl : ∀ c, Φ (nL c) = Ψ (nL c)) :
    Φ = Ψ := by
  have h := eq_top_of_nU_nL (Φ.toHomUnits.eqLocus Ψ.toHomUnits) (fun b => Units.ext (hn b)) fun c => Units.ext (hl c)
  ext g
  exact congrArg Units.val (show g ∈ Φ.toHomUnits.eqLocus Ψ.toHomUnits from h ▸ Subgroup.mem_top g)
end UpperTheory.ConvolutionTheory.R2
