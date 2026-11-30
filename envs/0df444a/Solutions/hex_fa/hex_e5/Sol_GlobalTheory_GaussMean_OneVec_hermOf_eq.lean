-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.hermOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:55.784024+00:00
-- url     : https://prove2.me/submissions/556353cd-9ff9-42f4-b632-74d6a70398a7

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_GaussMean_OneVec_hermOne_val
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
theorem _root_.solution (h : IsCMExt F E σ) (β : F) (hT) :
    hermOf R σ (fun _ _ : Fin 1 => algebraMap F E β) hT = hermOne R h (algebraMap F R β) := by
  apply Subtype.ext
  funext a b
  rw [hermOne_val R h]
  show inclR R (algebraMap F E β) = _
  rw [inclR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    IsScalarTower.algebraMap_apply F R (R ⊗[F] E)]
end GlobalTheory.GaussMean.OneVec
