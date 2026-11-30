-- Prove2me | solution 1 for GlobalTheory.T.nonDeg_raw_pairData_and_rankMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:15:22.048142+00:00
-- url     : https://prove2.me/submissions/ca5f6ab2-2ce8-4135-b465-0daba71022be

import Mathlib
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlaces
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlacesStatement
import Theorems.hex_4a.hex_6c.Thm_GlobalTheory_NonDegPair_nonDegenerate_and_rowConditionTwo_pairsOfPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (p : PairData Y d I), NDG Y → NonDeg (Y.raw p) V) ∧ RankMaximalOfNondegenerate := by
  first | exact @GlobalTheory.NonDegPair.nonDegenerate_and_rowConditionTwo_pairsOfPlaces | exact GlobalTheory.NonDegPair.nonDegenerate_and_rowConditionTwo_pairsOfPlaces | (intros; apply GlobalTheory.NonDegPair.nonDegenerate_and_rowConditionTwo_pairsOfPlaces <;> assumption)
end _root_.GlobalTheory.T
