-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.hermOne_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:55:34.49588+00:00
-- url     : https://prove2.me/submissions/fb67dc23-26b4-45e7-bb82-4c6213951e7f

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
variable [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution (h : IsCMExt F E σ) (t : R) (a b : Fin 1) :
    (hermOne R h t).1 a b = algebraMap R (R ⊗[F] E) t := rfl
end GlobalTheory.GaussMean.OneVec
