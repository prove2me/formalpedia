-- Prove2me | Theorems.hex_0e.hex_9c.Thm_Formalism_MainNotions_TestSideWords_vBB_sum
-- name    : Formalism.MainNotions.TestSideWords.vBB_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:32:29.539616+00:00
-- url     : https://prove2.me/theorems/0e9c558c-bc09-5eb3-812a-c4d95ad806c1
-- title:
--   Test Side Words: v BB sum
-- statement:
--   The Test Side Words construction uses the v BB sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L247-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L247-L256

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}

theorem Formalism.MainNotions.TestSideWords.vBB_sum (S : UniformizedDVR p O) {κ : Type} (T : Finset κ) (f : κ → MvPolynomial σ (KK O)) :
    T.inf (fun i => vBB (O := O) p (f i)) ≤ vBB (O := O) p (∑ i ∈ T, f i) := by sorry
