-- Prove2me | Theorems.hex_36.hex_d0.Thm_DiscreteGroups_sglob_DzRed_map_corner
-- name    : DiscreteGroups.sglob.DzRed.map_corner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:47.479799+00:00
-- url     : https://prove2.me/theorems/36d003a8-95fe-5de5-a11f-b94fe0ec2f08
-- title:
--   Dz Red: map corner
-- statement:
--   The Dz Red construction uses the map corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L148-L160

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

theorem DiscreteGroups.sglob.DzRed.map_corner {S : Type} [CommRing S] (f : R →+* S) {m : ℕ} (x : GL (Fin m) R) :
    GeneralLinearGroup.map f (corner x) = corner (GeneralLinearGroup.map f x) := by sorry
