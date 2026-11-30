-- Prove2me | solution 1 for GlobalTheory.LocalNormProd.nnnorm_natCast_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:41.957021+00:00
-- url     : https://prove2.me/submissions/64c3b742-6462-46ce-80b8-d7350c7f99cb

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Theorems.hex_68.hex_e2.Thm_GlobalTheory_LocalNormProd_natCast_eq_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalNormProd
theorem _root_.solution (n : ℕ) : ‖(n : Fv F v)‖₊ ≤ 1 := by
  rw [natCast_eq_embedding]
  exact NumberField.FinitePlace.norm_le_one F v _
end GlobalTheory.LocalNormProd
