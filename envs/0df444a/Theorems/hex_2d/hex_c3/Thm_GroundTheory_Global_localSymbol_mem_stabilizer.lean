-- Prove2me | Theorems.hex_2d.hex_c3.Thm_GroundTheory_Global_localSymbol_mem_stabilizer
-- name    : GroundTheory.Global.localSymbol_mem_stabilizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:20.833071+00:00
-- url     : https://prove2.me/theorems/2dc334bc-aff5-51d7-b26d-5a5313f06fad
-- title:
--   Global: local Symbol mem stabilizer
-- statement:
--   The Global construction uses the local Symbol mem stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L224-L227

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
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
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
variable [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.localSymbol_mem_stabilizer (w : PlacesOver L v) (x : (v.adicCompletion K)ˣ) :
    localSymbol L v x ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.1.asIdeal := by sorry
