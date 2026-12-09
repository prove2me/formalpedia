-- Prove2me | Theorems.hex_37.hex_fc.Thm_Formalism_MainNotions_TestSideWords_jointE_int_list
-- name    : Formalism.MainNotions.TestSideWords.jointE_int_list
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:34:02.712636+00:00
-- url     : https://prove2.me/theorems/37fc35a2-a41c-5adc-a392-13bfd73065a2
-- title:
--   Test Side Words: joint E int list
-- statement:
--   The Test Side Words construction uses the joint E int list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L179-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L179-L194

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum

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

theorem Formalism.MainNotions.TestSideWords.jointE_int_list {n' : ℕ} (S : UniformizedDVR p O) (hR : AdmissibleDVR p n' O) (ka : NIdx Dt → Fin K → ℤ)
    (dNo : TL J Dt.nL r → ℕ) (l : List (NIdx Dt)) (F : MvPolynomial (TL J Dt.nL r × Fin K) (KK O))
    (hF : F ∈ Pol (KK O) K dNo) (hB : InBB (O := O) p F) :
    ((p : KK O) ^ (l.map (costN K Dt dNo)).sum) • (l.map fun i => eeN D K Dt i (ka i)).prod F ∈ Pol (KK O) K dNo ∧
    InBB (O := O) p (((p : KK O) ^ (l.map (costN K Dt dNo)).sum) • (l.map fun i => eeN D K Dt i (ka i)).prod F) := by sorry
