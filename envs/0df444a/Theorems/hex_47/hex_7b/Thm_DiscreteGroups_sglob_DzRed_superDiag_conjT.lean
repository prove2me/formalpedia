-- Prove2me | Theorems.hex_47.hex_7b.Thm_DiscreteGroups_sglob_DzRed_superDiag_conjT
-- name    : DiscreteGroups.sglob.DzRed.superDiag_conjT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:08.385193+00:00
-- url     : https://prove2.me/theorems/477bf65e-cc9b-567f-babf-316c844e5c68
-- title:
--   Dz Red: super Diag conj T
-- statement:
--   The Dz Red construction uses the super Diag conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L53-L62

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

theorem DiscreteGroups.sglob.DzRed.superDiag_conjT {n : ℕ} (a : GL (Fin n) R) :
    superDiag (longElt n R * GlobalTheory.CuspRep.invT n R a * (longElt n R)⁻¹) = superDiag a⁻¹ := by sorry
