-- Prove2me | solution 2 for GlobalTheory.ThK.IsoCoset.incl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:31.74605+00:00
-- url     : https://prove2.me/submissions/35f457af-7de9-4b81-ab7b-3823c4b99c54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrization
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoCoset
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]
namespace GlobalTheory.ThK.IsoCoset
theorem _root_.solution : Function.Injective (inclR (F := F) (E := E) (AF F)) := by
  haveI : Nontrivial (AF F) := (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F).nontrivial
  haveI : Nontrivial (AF F ⊗[F] E) := inferInstance
  exact (inclR (F := F) (E := E) (AF F)).injective
end GlobalTheory.ThK.IsoCoset
