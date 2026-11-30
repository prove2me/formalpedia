-- Prove2me | solution 1 for N25.Endgame.ternary_place_counts25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:22:09.703196+00:00
-- url     : https://prove2.me/submissions/8899a001-4190-4ef3-812e-496672d31717

import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Theorems.hex_b5.hex_8c.Thm_N25_Endgame_canonicalF9_degreeOnePlace_count25
import Theorems.hex_12.hex_4f.Thm_N25_Endgame_canonicalF27_degreeOnePlace_count25
import Theorems.hex_8a.hex_2e.Thm_N25_Endgame_canonicalF81_degreeOnePlace_count25
import Theorems.hex_cd.hex_b1.Thm_N25_Endgame_canonicalF3_degreeOnePlace_count25
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81
import Theorems.hex_06.hex_2d.Thm_N25_Endgame_xHGood_degreeOnePlace_card_eq_canonical25

/-! Transport of the full canonical place census to the specified modular finite forms. -/
noncomputable section

namespace N25.Endgame

open N25

open MazurProof.RationalPointsN25QuotientWeilThree

/-- The four ternary finite forms have the full canonical place counts. -/
theorem _root_.solution :
    Nat.card {P : AlgebraicCurve.Place (ZMod 3) F₃25 // P.deg = 1} = 5 ∧
    Nat.card {P : AlgebraicCurve.Place F9 (FBase F9) // P.deg = 1} = 5 ∧
    Nat.card {P : AlgebraicCurve.Place F27 (FBase F27) // P.deg = 1} = 20 ∧
    Nat.card {P : AlgebraicCurve.Place F81 (FBase F81) // P.deg = 1} = 89 := by
  rw [xHGood_degreeOnePlace_card_eq_canonical25 3 (Or.inr rfl) (ZMod 3),
    xHGood_degreeOnePlace_card_eq_canonical25 3 (Or.inr rfl) F9,
    xHGood_degreeOnePlace_card_eq_canonical25 3 (Or.inr rfl) F27,
    xHGood_degreeOnePlace_card_eq_canonical25 3 (Or.inr rfl) F81]
  exact ⟨canonicalF3_degreeOnePlace_count25, canonicalF9_degreeOnePlace_count25,
    canonicalF27_degreeOnePlace_count25, canonicalF81_degreeOnePlace_count25⟩

end N25.Endgame
