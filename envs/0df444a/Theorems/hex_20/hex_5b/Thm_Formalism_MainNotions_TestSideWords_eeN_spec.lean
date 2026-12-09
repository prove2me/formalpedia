-- Prove2me | Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
-- name    : Formalism.MainNotions.TestSideWords.eeN_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:16:09.438685+00:00
-- url     : https://prove2.me/theorems/205bfc12-a2fa-5d16-8f42-16ad4c1d53e8
-- title:
--   Test Side Words: ee N spec
-- statement:
--   The Test Side Words construction uses the ee N spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L45-L50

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
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.TestSideWords.eeN_spec (i : NIdx Dt) :
    (∀ mu, IsIsoProj (normE p K Dt i) mu (eeN D K Dt i mu)) ∧
      ∀ G : MvPolynomial (TL J Dt.nL r × Fin K) (KK O), ∃ T : Finset (Fin K → ℤ),
        G = ∑ mu ∈ T, eeN D K Dt i mu G ∧ ∀ mu, eeN D K Dt i mu G ∈ isoSub (normE p K Dt i) mu := by sorry
