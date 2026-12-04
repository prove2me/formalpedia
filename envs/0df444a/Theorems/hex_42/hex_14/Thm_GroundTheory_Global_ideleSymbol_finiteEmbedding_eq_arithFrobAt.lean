-- Prove2me | Theorems.hex_42.hex_14.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding_eq_arithFrobAt
-- name    : GroundTheory.Global.ideleSymbol_finiteEmbedding_eq_arithFrobAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:01.180454+00:00
-- url     : https://prove2.me/theorems/42140a25-dff7-529e-924d-d9dd9a1fc687
-- title:
--   Global: idele Symbol finite Embedding eq arith Frob At
-- statement:
--   The Global construction uses the idele Symbol finite Embedding eq arith Frob At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/Frobenius.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/Frobenius.lean#L96-L99

import Mathlib
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_b6.hex_a0.Def_GroundTheory_LocalFields_MaximalUnramifiedIntegers
import Definitions.hex_68.hex_ab.Def_GroundTheory_LocalFields_TameExtension
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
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
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

theorem GroundTheory.Global.ideleSymbol_finiteEmbedding_eq_arithFrobAt (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {π : (v.adicCompletion K)ˣ} (hπ : ord (π : v.adicCompletion K) = 1) :
    ideleSymbol K L (IdeleGroup.finiteEmbedding v π) = arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal := by sorry
