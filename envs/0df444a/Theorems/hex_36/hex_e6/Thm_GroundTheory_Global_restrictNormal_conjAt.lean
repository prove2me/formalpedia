-- Prove2me | Theorems.hex_36.hex_e6.Thm_GroundTheory_Global_restrictNormal_conjAt
-- name    : GroundTheory.Global.restrictNormal_conjAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:54.149147+00:00
-- url     : https://prove2.me/theorems/36e6bfa9-c392-5c16-bdf1-36ca509b6835
-- title:
--   Global: restrict Normal conj At
-- statement:
--   The Global construction uses the restrict Normal conj At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L88-L99

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
omit [NumberField K] [NumberField L] [NumberField M]

theorem GroundTheory.Global.restrictNormal_conjAt [IsGalois K L] [IsGalois K M] (w : InfinitePlace M)
    (hv : (w.comap (algebraMap K M)).IsReal) :
    (conjAt K w).restrictNormal L = conjAt K (w.comap (algebraMap L M)) := by sorry
