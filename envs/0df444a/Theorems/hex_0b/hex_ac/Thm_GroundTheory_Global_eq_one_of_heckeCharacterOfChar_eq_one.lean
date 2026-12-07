-- Prove2me | Theorems.hex_0b.hex_ac.Thm_GroundTheory_Global_eq_one_of_heckeCharacterOfChar_eq_one
-- name    : GroundTheory.Global.eq_one_of_heckeCharacterOfChar_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:52.641835+00:00
-- url     : https://prove2.me/theorems/0bacce5f-76cb-5a1a-8079-572557065d91
-- title:
--   Global: eq one of hecke Character Of Char eq one
-- statement:
--   The Global construction uses the eq one of hecke Character Of Char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L97-L105

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
universe u

theorem GroundTheory.Global.eq_one_of_heckeCharacterOfChar_eq_one {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (χ : Gal(L/K) →* ℂˣ) (h : heckeCharacterOfChar χ = 1) :
    χ = 1 := by sorry
