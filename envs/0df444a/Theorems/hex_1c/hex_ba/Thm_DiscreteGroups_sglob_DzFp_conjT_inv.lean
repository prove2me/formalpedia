-- Prove2me | Theorems.hex_1c.hex_ba.Thm_DiscreteGroups_sglob_DzFp_conjT_inv
-- name    : DiscreteGroups.sglob.DzFp.conjT_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:27.06388+00:00
-- url     : https://prove2.me/theorems/1cbaddd0-e778-5006-9614-95d175a14050
-- title:
--   Dz Fp: conj T inv
-- statement:
--   The Dz Fp construction uses the conj T inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L56-L60

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzFp.conjT_inv {n : ℕ} (u : GL (Fin n) R) :
    longElt n R * GlobalTheory.CuspRep.invT n R u⁻¹ * (longElt n R)⁻¹ =
      (longElt n R * GlobalTheory.CuspRep.invT n R u * (longElt n R)⁻¹)⁻¹ := by sorry
