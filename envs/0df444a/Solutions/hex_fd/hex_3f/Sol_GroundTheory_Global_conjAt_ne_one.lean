-- Prove2me | solution 1 for GroundTheory.Global.conjAt_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:46.432801+00:00
-- url     : https://prove2.me/submissions/cc97deae-2f3e-4b7a-b63b-30c0f0e4101a

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution [IsGalois K L] {w : InfinitePlace L} (hw : w.IsRamified K) :
    conjAt K w ≠ 1 :=
  (isConj_ne_one_iff (isConj_conjAt hw)).2 fun h ↦
    not_isReal_iff_isComplex.2 (isRamified_iff.1 hw).1 (isReal_iff.2 h)
end GroundTheory.Global
