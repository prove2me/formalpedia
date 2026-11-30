-- Prove2me | Theorems.hex_34.hex_13.Thm_DiscreteGroups_sglob_DzRed_mul_longElt_apply
-- name    : DiscreteGroups.sglob.DzRed.mul_longElt_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:40.395674+00:00
-- url     : https://prove2.me/theorems/3413776a-b7a6-543e-8ded-9fd82cac0a0c
-- title:
--   Dz Red: mul long Elt apply
-- statement:
--   The Dz Red construction uses the mul long Elt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L21-L28

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzRed.mul_longElt_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * (longElt n R : Matrix (Fin n) (Fin n) R)) i j = A i j.rev := by sorry
