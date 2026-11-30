-- Prove2me | solution 1 for GlobalTheory.RowLev.ES_eq_zSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:47.722282+00:00
-- url     : https://prove2.me/submissions/b83000c3-e735-429c-b5a6-4d8613f5830e

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Polynomial
variable (D : D7)
attribute [local instance] GlobalTheory.RowLev.factTypePrime
attribute [local instance] GlobalTheory.RowLev.neZeroTypePrime
variable {D}
namespace GlobalTheory.RowLev
theorem _root_.solution (S : Set (Tup2 D)) :
    ES D S = zSet (ι := Σ k : Fin 2, D.nd.PlG k) (G := fun kv => GL (Fin D.R.r) (ZMod (D.host.g kv.1)))
      (Lab := fun kv => (ZMod (D.host.g kv.1))[X]) (fun kv => D.ntypes.eSer kv.1)
      {t | (fun k v => t ⟨k, v⟩) ∈ S} := by
  rw [ES_eq_finsum]
  symm
  refine finsum_mem_eq_of_bijOn (fun t k v => t ⟨k, v⟩) ⟨fun t ht => ht, fun t _ t' _ h => ?_, fun t ht => ?_⟩
    fun t _ => rfl
  · exact funext fun kv => congrFun (congrFun h kv.1) kv.2
  · exact ⟨fun kv => t kv.1 kv.2, ht, rfl⟩
end GlobalTheory.RowLev
