-- Prove2me | Theorems.hex_37.hex_fd.Thm_Formalism_MainNotions_G_PolBridge_uz_of_stable
-- name    : Formalism.MainNotions.G.PolBridge.uz_of_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:48:02.656423+00:00
-- url     : https://prove2.me/theorems/37fd1c7b-2054-581e-9661-07f4e63aa531
-- title:
--   Pol Bridge: uz of stable
-- statement:
--   The Pol Bridge construction uses the uz of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L25-L48

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.PolBridge.uz_of_stable (Lt : Letters (Fin N)) (S : Set (Fin N)) (W : Submodule K (MvPolynomial (Fin N × Fin r) K))
    (hW : ∀ c d : Fin r, ∀ x ∈ W, glAct K Lt S c d x ∈ W) :
    ∀ g ∈ polUZgens K Lt S, ∀ x ∈ W, g x ∈ W := by sorry
