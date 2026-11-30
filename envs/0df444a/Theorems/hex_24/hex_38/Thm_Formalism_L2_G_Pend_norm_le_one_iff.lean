-- Prove2me | Theorems.hex_24.hex_38.Thm_Formalism_L2_G_Pend_norm_le_one_iff
-- name    : Formalism.L2.G.Pend.norm_le_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:27:28.807127+00:00
-- url     : https://prove2.me/theorems/2438771d-612b-5dec-b0b1-19f6d44f9b59
-- title:
--   Pend: norm le one iff
-- statement:
--   The Pend construction uses the norm le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L110-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WittEmbeddingsCompatible.lean#L110-L130

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (i : Kf →+* ℂ_[p]) (hi : ∀ x : O, ‖i (algebraMap O Kf x)‖ ≤ 1)
include hi

theorem Formalism.L2.G.Pend.norm_le_one_iff [IsFractionRing O Kf] (x : Kf) : ‖i x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap O Kf) := by sorry
