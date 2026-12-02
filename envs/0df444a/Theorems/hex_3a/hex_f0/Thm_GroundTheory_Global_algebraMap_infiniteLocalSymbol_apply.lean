-- Prove2me | Theorems.hex_3a.hex_f0.Thm_GroundTheory_Global_algebraMap_infiniteLocalSymbol_apply
-- name    : GroundTheory.Global.algebraMap_infiniteLocalSymbol_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:32:09.612578+00:00
-- url     : https://prove2.me/theorems/3af09c9e-a1bd-5271-a07d-70807c9cb845
-- title:
--   Global: algebra Map infinite Local Symbol apply
-- statement:
--   The Global construction uses the algebra Map infinite Local Symbol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L172-L182

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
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
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : InfinitePlace K)

theorem GroundTheory.Global.algebraMap_infiniteLocalSymbol_apply (w : v.placesOver L) (x : v.Completionˣ) (l : L) :
    algebraMap L (w : InfinitePlace L).Completion (infiniteLocalSymbol L v x l) =
      InfinitePlace.localSymbol v (w : InfinitePlace L) x
        (algebraMap L (w : InfinitePlace L).Completion l) := by sorry
