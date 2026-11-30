-- Prove2me | Theorems.hex_18.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_jm_HL_basis
-- name    : Formalism.MainNotions.G.LatticeSystems.jm_HL_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:51:16.412053+00:00
-- url     : https://prove2.me/theorems/18db6c79-aafb-4ecf-b1a9-7f22273f5f7d
-- title:
--   Lattice Systems: jm HL basis
-- statement:
--   The Lattice Systems construction uses the jm HL basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3691-L3725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3691-L3725

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jm_HL_basis (G : GAtP p) (v : Fin G.P.nV) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    ∃ (I : Type) (_ : Finite I) (b0 : Module.Basis I G.Kf (Vsp G.Kf (G.P.lam0 v))),
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv = Submodule.span G.O (Set.range b0) := by sorry
