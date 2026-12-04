-- Prove2me | Theorems.hex_0d.hex_99.Thm_DiscreteGroups_sglob_DzFe_cyc_mul_apply_rot
-- name    : DiscreteGroups.sglob.DzFe.cyc_mul_apply_rot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:14.662041+00:00
-- url     : https://prove2.me/theorems/0d990f68-54ef-5a7e-97ac-db77d8de563b
-- title:
--   Dz Fe: cyc mul apply rot
-- statement:
--   The Dz Fe construction uses the cyc mul apply rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L17-L26

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}

theorem DiscreteGroups.sglob.DzFe.cyc_mul_apply_rot {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod g)) (i l : Fin n) :
    ((cyc g n : Matrix (Fin n) (Fin n) (ZMod g)) * M) i l = M ((finRotate n)⁻¹ i) l := by sorry
