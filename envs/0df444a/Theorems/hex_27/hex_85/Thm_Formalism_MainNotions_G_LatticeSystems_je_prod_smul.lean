-- Prove2me | Theorems.hex_27.hex_85.Thm_Formalism_MainNotions_G_LatticeSystems_je_prod_smul
-- name    : Formalism.MainNotions.G.LatticeSystems.je_prod_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:09:00.101896+00:00
-- url     : https://prove2.me/theorems/27851553-63a8-4714-b85b-9c1194c2d3e2
-- title:
--   Lattice Systems: je prod smul
-- statement:
--   The Lattice Systems construction uses the je prod smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2904-L2906
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2904-L2906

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

theorem Formalism.MainNotions.G.LatticeSystems.je_prod_smul {ι K A : Type*} [Fintype ι] [CommSemiring K] [CommSemiring A] [Algebra K A]
    (c : ι → K) (x : ι → A) : (∏ i, c i) • ∏ i, x i = ∏ i, c i • x i := by sorry
