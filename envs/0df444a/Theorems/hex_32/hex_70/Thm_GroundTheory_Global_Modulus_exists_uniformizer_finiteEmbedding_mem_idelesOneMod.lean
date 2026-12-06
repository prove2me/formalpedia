-- Prove2me | Theorems.hex_32.hex_70.Thm_GroundTheory_Global_Modulus_exists_uniformizer_finiteEmbedding_mem_idelesOneMod
-- name    : GroundTheory.Global.Modulus.exists_uniformizer_finiteEmbedding_mem_idelesOneMod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:51.284247+00:00
-- url     : https://prove2.me/theorems/3270b823-2ab8-5a4b-b85f-3e80e28fcab6
-- title:
--   Modulus: exists uniformizer finite Embedding mem ideles One Mod
-- statement:
--   The Modulus construction uses the exists uniformizer finite Embedding mem ideles One Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L45-L64

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)

theorem GroundTheory.Global.Modulus.exists_uniformizer_finiteEmbedding_mem_idelesOneMod {v : HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ 𝔪.ideal) :
    ∃ π : (v.adicCompletion K)ˣ, LocalField.ord (π : v.adicCompletion K) = 1 ∧
      ∃ _ : finiteEmbedding v π ∈ 𝔪.idelesOneMod,
        toFractionalIdeal (finiteEmbedding v π) = primeIdealUnit v := by sorry
