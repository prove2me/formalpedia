-- Prove2me | Theorems.hex_08.hex_75.Thm_Formalism_L2_G_Cmp_colSpan_mul_le
-- name    : Formalism.L2.G.Cmp.colSpan_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:14.922258+00:00
-- url     : https://prove2.me/theorems/0875b42f-95d0-5df4-bee4-4ef5514b6dfb
-- title:
--   Cmp: col Span mul le
-- statement:
--   The Cmp construction uses the col Span mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L38-L48

import Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq] {k : ℕ}

theorem Formalism.L2.G.Cmp.colSpan_mul_le (g : Matrix (Fin k) (Fin k) Qq) (U : Matrix (Fin k) (Fin k) W) :
    colSpan W (g * U.map (algebraMap W Qq)) ≤ colSpan W g := by sorry
