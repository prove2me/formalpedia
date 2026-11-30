-- Prove2me | Theorems.hex_2c.hex_f2.Thm_DiscreteGroups_sglob_DzFp_map_finsum_lower
-- name    : DiscreteGroups.sglob.DzFp.map_finsum_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:14:22.868792+00:00
-- url     : https://prove2.me/theorems/2cf27f5a-eac8-58f7-bf2f-f56ba5ba5238
-- title:
--   Dz Fp: map finsum lower
-- statement:
--   The Dz Fp construction uses the map finsum lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L95-L97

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

theorem DiscreteGroups.sglob.DzFp.map_finsum_lower {m : ℕ} (f : V →ₗ[ℂ] ℂ) (F : lowB k m → V) : f (∑ᶠ b, F b) = ∑ᶠ b, f (F b) := by sorry
