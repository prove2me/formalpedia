-- Prove2me | Theorems.hex_31.hex_ac.Thm_Formalism_L2_G_Pend_dvd_of_norm_le
-- name    : Formalism.L2.G.Pend.dvd_of_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:39.033311+00:00
-- url     : https://prove2.me/theorems/31ac72af-9f18-5a30-8f35-674f9e2c2419
-- title:
--   Pend: dvd of norm le
-- statement:
--   The Pend construction uses the dvd of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L29-L36

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.G.Pend.dvd_of_norm_le {x : WW p} {N : ℕ} (h : ‖wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ N) : (p : WW p) ^ N ∣ x := by sorry
