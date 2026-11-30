-- Prove2me | Theorems.hex_44.hex_4e.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:08.796078+00:00
-- url     : https://prove2.me/theorems/444e3c7b-6ca4-5a5d-90b6-d1d574c2991f
-- title:
--   P2 M Formalism Main Notions G Lattice Systems ch cancel  ce8078b86b01: P2 M Formalism Main Notions G Lattice Systems ch cancel  ce8078b86b01
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems ch cancel  ce8078b86b01 construction uses the P2 M Formalism Main Notions G Lattice Systems ch cancel  ce8078b86b01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L852-L854
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L852-L854

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01 (G : GAtP p) (v : Fin G.P.nV) {X : Type*} [AddCommGroup X] [Module G.Kf X] (t : ℕ) (x : X) :
    (algebraMap G.O G.Kf G.P.w ^ (-(t : ℤ))) • (algebraMap G.O G.Kf G.P.w ^ (t : ℤ)) • x = x := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«ch_cancel'» := P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01
