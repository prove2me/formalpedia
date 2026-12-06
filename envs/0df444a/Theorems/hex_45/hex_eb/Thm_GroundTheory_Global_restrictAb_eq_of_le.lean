-- Prove2me | Theorems.hex_45.hex_eb.Thm_GroundTheory_Global_restrictAb_eq_of_le
-- name    : GroundTheory.Global.restrictAb_eq_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:43.718593+00:00
-- url     : https://prove2.me/theorems/45eb196f-239b-533e-95b0-5ab7b75c4f6f
-- title:
--   Global: restrict Ab eq of le
-- statement:
--   The Global construction uses the restrict Ab eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L33-L41

import Mathlib
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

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
open IsDedekindDomain NumberField IntermediateField IdeleGroup GroundTheory.LocalField SemiLocal
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable [IsGalois K Ω]
omit [NumberField K]

theorem GroundTheory.Global.restrictAb_eq_of_le {L L' : IntermediateField K Ω} [Normal K L] [Normal K L']
    (hL' : L' ≤ maximalAbelianExtension K Ω) (h : L ≤ L')
    {σ τ : maximalAbelianExtension K Ω ≃ₐ[K] maximalAbelianExtension K Ω}
    (hστ : restrictAb L' hL' σ = restrictAb L' hL' τ) :
    restrictAb L (h.trans hL') σ = restrictAb L (h.trans hL') τ := by sorry
