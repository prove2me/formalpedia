-- Prove2me | Theorems.hex_38.hex_dd.Thm_GlobalTheory_TwistChoice_mem_below
-- name    : GlobalTheory.TwistChoice.mem_below
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:56:59.450913+00:00
-- url     : https://prove2.me/theorems/38dd216a-8220-5783-bc43-13b47b6bd9f9
-- title:
--   Twist Choice: mem below
-- statement:
--   The Twist Choice construction uses the mem below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsReadsAtOfCover.lean#L153-L154

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable (D : D7)
variable {D}

theorem GlobalTheory.TwistChoice.mem_below (w : D.what₂.places.Pl) (x : 𝓞 ↥D.LL0) :
    x ∈ (below w).asIdeal ↔ 0 < D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL) := by sorry
