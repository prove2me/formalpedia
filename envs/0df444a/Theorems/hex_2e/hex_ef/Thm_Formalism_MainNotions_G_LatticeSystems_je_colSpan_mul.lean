-- Prove2me | Theorems.hex_2e.hex_ef.Thm_Formalism_MainNotions_G_LatticeSystems_je_colSpan_mul
-- name    : Formalism.MainNotions.G.LatticeSystems.je_colSpan_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:55.29109+00:00
-- url     : https://prove2.me/theorems/2eef7879-69c6-56da-a40d-2bdb0ff3f836
-- title:
--   Lattice Systems: je col Span mul
-- statement:
--   The Lattice Systems construction uses the je col Span mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2908-L2913
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2908-L2913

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

theorem Formalism.MainNotions.G.LatticeSystems.je_colSpan_mul {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ}
    (g h : Matrix (Fin k) (Fin k) Kf) :
    (colSpan O h).map ((Matrix.mulVecLin g).restrictScalars O) = colSpan O (g * h) := by sorry
