-- Prove2me | Theorems.hex_0b.hex_30.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO
-- name    : Formalism.MainNotions.G.LatticeSystems.je_extO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:17:44.411056+00:00
-- url     : https://prove2.me/theorems/0b304a8c-a277-4553-8547-e08b9ff6c3fd
-- title:
--   Lattice Systems: je ext O
-- statement:
--   The Lattice Systems construction uses the je ext O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3010-L3019
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3010-L3019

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.je_extO (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (s : Fin (G.P.n' v))
    (Lv : Lat G v) :
    extO G.O (G.P.ι v) (G.P.σ v) s.val (Lv.map (nt_phi (G.P.W v) A)) =
      (extO G.O (G.P.ι v) (G.P.σ v) s.val Lv).map ((Matrix.mulVecLin (je_g G v A s)).restrictScalars G.O) := by sorry
