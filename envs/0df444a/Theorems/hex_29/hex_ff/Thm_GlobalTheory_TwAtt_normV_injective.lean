-- Prove2me | Theorems.hex_29.hex_ff.Thm_GlobalTheory_TwAtt_normV_injective
-- name    : GlobalTheory.TwAtt.normV_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:12:38.84757+00:00
-- url     : https://prove2.me/theorems/29ffe104-b9ec-5c44-b71f-383ce04f94c0
-- title:
--   Tw Att: norm V injective
-- statement:
--   The Tw Att construction uses the norm V injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharpolySmulMap.lean#L51-L55

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 CongruenceSubgroup
open scoped Matrix MatrixGroups ModularForm
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.TwAtt

theorem GlobalTheory.TwAtt.normV_injective : Function.Injective (normV : HeightOneSpectrum (𝓞 ℚ) → ℕ) := by sorry
