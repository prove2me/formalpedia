-- Prove2me | Theorems.hex_22.hex_df.Thm_Formalism_L2_G_finite_classSet_of_finiteIndex
-- name    : Formalism.L2.G.finite_classSet_of_finiteIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:36.860866+00:00
-- url     : https://prove2.me/theorems/22df8a2a-5799-5e0d-9efb-b02cf6f9f265
-- title:
--   G: finite class Set of finite Index
-- statement:
--   The G construction uses the finite class Set of finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L199-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L199-L218

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.finite_classSet_of_finiteIndex {G : Type} [Group G] (Γ K K' : Subgroup G) (_h : K' ≤ K) [Finite (ClassSet Γ K)]
    [Finite (K ⧸ K'.subgroupOf K)] : Finite (ClassSet Γ K') := by sorry
