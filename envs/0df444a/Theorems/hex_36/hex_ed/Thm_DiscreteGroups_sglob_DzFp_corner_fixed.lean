-- Prove2me | Theorems.hex_36.hex_ed.Thm_DiscreteGroups_sglob_DzFp_corner_fixed
-- name    : DiscreteGroups.sglob.DzFp.corner_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:15:17.533065+00:00
-- url     : https://prove2.me/theorems/36ed19d9-71bb-5f8f-8c8f-dcd81a40c311
-- title:
--   Dz Fp: corner fixed
-- statement:
--   The Dz Fp construction uses the corner fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L87-L93

import Mathlib
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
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
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.DzFp.corner_fixed {m : ℕ} (ρ : Representation ℂ (GL (Fin (m + 1)) k) V) (v : V) (b' : GL (Fin m) k)
    (hb' : b' ∈ lowB k m) :
    ρ (corner b') (∑ᶠ b : lowB k m, ρ (corner (b : GL (Fin m) k)) v) = ∑ᶠ b : lowB k m, ρ (corner (b : GL (Fin m) k)) v := by sorry
