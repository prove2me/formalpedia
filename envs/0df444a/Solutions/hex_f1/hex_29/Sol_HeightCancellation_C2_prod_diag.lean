-- Prove2me | solution 1 for HeightCancellation.C2.prod_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:04.610132+00:00
-- url     : https://prove2.me/submissions/c2792578-d10b-47c6-97ff-f85dcd93ac3e

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_df.hex_1f.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ValDetFac
import Theorems.hex_f6.hex_65.Thm_HeightCancellation_C2_prod_col
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_self_of_triangular
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C2
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open GroundTheory.Heights₂.Heights.LowerBoundFree (valAt)
variable {p q : ℕ}
open Classical
namespace HeightCancellation.C2
theorem _root_.solution {R : Type} [CommRing R] {B : Matrix (Fin (p + q)) (Fin (p + q)) R} (hB : B.BlockTriangular id)
    (i : Fin (p + q)) : ∏ a ∈ Finset.Iic i, B (SquareStatements.Sing.col p q a) (SquareStatements.Sing.col p q a) =
      detFac p i B * if IsProperStep (p + q) p i then ∏ c ∈ stepCols (p + q) p i, B c c else 1 := by
  have hi := i.2
  rw [prod_col (fun c => B c c), detFac, MinorCalc.minorIJ_self_of_triangular B hB,
    MinorCalc.minorIJ_self_of_triangular B hB]
  unfold IsProperStep stepCols wIdx omIdx
  have key : ∀ {P Q : Fin (p + q) → Prop} [DecidablePred P] [DecidablePred Q], (∀ c, P c ↔ Q c) →
      ∏ c ∈ Finset.univ.filter P, B c c = ∏ c ∈ Finset.univ.filter Q, B c c := fun h => by
    rw [Finset.filter_congr fun c _ => h c]
  have key0 : ∀ {P : Fin (p + q) → Prop} [DecidablePred P], (∀ c, ¬ P c) →
      ∏ c ∈ Finset.univ.filter P, B c c = 1 := fun h => by
    rw [Finset.filter_eq_empty_iff.2 fun c _ => h c, Finset.prod_empty]
  by_cases hN : (i : ℕ) + 1 = p + q
  · rw [if_pos (by omega), if_pos hN, if_neg (fun h => h.2 hN), mul_one]
    congr 1
    · exact key fun c => by have := c.2; omega
    · exact key fun c => by have := c.2; omega
  · rw [if_neg hN, mul_one]
    rcases lt_trichotomy ((i : ℕ) + 1) p with h | h | h
    · rw [if_neg (by omega), if_pos ⟨h.ne, hN⟩, one_mul, key0 (P := fun c => (c : ℕ) < q ∧ (c : ℕ) + p ≤ i)
        (fun c => by omega), mul_one]
      exact key fun c => by rw [if_pos h.le]; omega
    · rw [if_pos h.ge, if_neg (fun h' => h'.1 h), key0 (P := fun c => (c : ℕ) < q ∧ (c : ℕ) + p ≤ i)
        (fun c => by omega)]
      congr 1
      exact key fun c => by have := c.2; omega
    · rw [if_pos h.le, if_pos ⟨h.ne', hN⟩]
      congr 1
      · exact key fun c => by have := c.2; omega
      · exact key fun c => by rw [if_neg (by omega)]; omega
end HeightCancellation.C2
