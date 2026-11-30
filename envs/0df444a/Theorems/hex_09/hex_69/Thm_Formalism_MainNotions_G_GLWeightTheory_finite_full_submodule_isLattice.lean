-- Prove2me | Theorems.hex_09.hex_69.Thm_Formalism_MainNotions_G_GLWeightTheory_finite_full_submodule_isLattice
-- name    : Formalism.MainNotions.G.GLWeightTheory.finite_full_submodule_isLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:32.191345+00:00
-- url     : https://prove2.me/theorems/09692a18-0dea-490f-bed6-a7d16c61cfff
-- title:
--   GLWeight Theory: finite full submodule is Lattice
-- statement:
--   The GLWeight Theory construction uses the finite full submodule is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsNonzeroMultipleMemLattice.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsNonzeroMultipleMemLattice.lean#L12-L15

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_75.hex_8a.Def_Lemmata_GeneralBFactLeftVersion_Imports
import Definitions.hex_d1.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsNonzeroMultipleMemLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.finite_full_submodule_isLattice {O : Type} [CommRing O] [IsDomain O]
    {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
    (M : Submodule O V) (hfg : M.FG) (hM : MQ (K := KK O) M = ⊤) : Submodule.IsLattice (KK O) M := by sorry
