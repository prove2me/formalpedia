-- Prove2me | Theorems.hex_31.hex_76.Thm_DiscreteGroups_sglob_DzRed_tilde_corner_unip
-- name    : DiscreteGroups.sglob.DzRed.tilde_corner_unip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:46.872107+00:00
-- url     : https://prove2.me/theorems/3176448a-9bc8-592b-bc70-47720c6876cf
-- title:
--   Dz Red: tilde corner unip
-- statement:
--   The Dz Red construction uses the tilde corner unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L121-L127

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

theorem DiscreteGroups.sglob.DzRed.tilde_corner_unip {m : ℕ} {u : GL (Fin m) R} (hu : u ∈ unipB R (Fin m)) (x : GL (Fin m) R) :
    ∃ u₁ ∈ unipB R (Fin (m + 1)), ∃ u₂ ∈ unipB R (Fin m),
      tilde (corner (u * x)) = u₁ * tilde (corner x) ∧ tilde (u * x) = u₂ * tilde x ∧
        superDiag u₁ = superDiag u₂ := by sorry
