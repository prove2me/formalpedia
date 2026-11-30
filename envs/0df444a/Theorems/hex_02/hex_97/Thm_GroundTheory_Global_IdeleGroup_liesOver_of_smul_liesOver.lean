-- Prove2me | Theorems.hex_02.hex_97.Thm_GroundTheory_Global_IdeleGroup_liesOver_of_smul_liesOver
-- name    : GroundTheory.Global.IdeleGroup.liesOver_of_smul_liesOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:01.508344+00:00
-- url     : https://prove2.me/theorems/02970751-230f-51a2-a322-95efe9ec4d69
-- title:
--   Idele Group: lies Over of smul lies Over
-- statement:
--   The Idele Group construction uses the lies Over of smul lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L196-L199

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L]

theorem GroundTheory.Global.IdeleGroup.liesOver_of_smul_liesOver (σ : L ≃ₐ[K] L) {w : HeightOneSpectrum (𝓞 L)}
    (h : (σ • w).asIdeal.LiesOver v.asIdeal) : w.asIdeal.LiesOver v.asIdeal := by sorry
