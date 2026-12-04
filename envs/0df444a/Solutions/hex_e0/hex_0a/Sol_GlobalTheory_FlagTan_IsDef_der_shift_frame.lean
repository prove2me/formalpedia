-- Prove2me | solution 1 for GlobalTheory.FlagTan.IsDef.der_shift_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:52:13.027953+00:00
-- url     : https://prove2.me/submissions/091d1de4-7737-4588-97f1-842c1261fc1f

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Theorems.hex_23.hex_e7.Thm_GlobalTheory_FlagTan_existsUnique_isVert
import Theorems.hex_1f.hex_a8.Thm_GlobalTheory_FlagTan_IsDef_der_shift
import Theorems.hex_64.hex_44.Thm_GlobalTheory_FlagTan_IsVert_der_of_triangular
import Theorems.hex_3a.hex_99.Thm_GlobalTheory_FlagTan_sum_FIx
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open TrivSqZeroExt hiding map lift
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open DeRham Cris
variable {K : Type} [Field K] [Algebra c.F K] {K₀ : Type} [CommRing K₀] [Algebra c.F K₀]
namespace GlobalTheory.FlagTan
namespace IsDef
theorem _root_.solution {y : FrPt Xo c K} {v : VIx Dw → FrPt Xo c (DualNumber K)}
    (hv : ∀ k : VIx Dw, IsVert y (Pi.single k.toF (1 : K)) (v k)) {N : FIx Dw → K}
    {w w' : FrPt Xo c (DualNumber K)} (h : IsDef y w) (h' : IsShift N w w') (φ : K₀ →ₐ[c.F] K) (e : Ix Dw → ℤ) :
    ∃ a : K, ∀ s ∈ secK Xo c K₀ e,
      der φ w' s = der φ w s + ∑ k : VIx Dw, N k.toF * der φ (v k) s + a * val φ y s := by
  choose z hz hu using fun k : FIx Dw => existsUnique_isVert y (Pi.single k (1 : K))
  have : ∀ k : FIx Dw, ∃ a : K, k ∉ Set.range VIx.toF → ∀ s ∈ secK Xo c K₀ e, der φ (z k) s = a * val φ y s :=
    fun k => by
      by_cases hk : k ∈ Set.range VIx.toF
      · exact ⟨0, fun h => absurd hk h⟩
      · refine ((hz k).der_of_triangular (fun σ i j hij => Pi.single_eq_of_ne ?_ _) φ e).imp fun a ha _ => ha
        rintro rfl
        exact hk ⟨⟨σ, (i, j), hij⟩, rfl⟩
  choose a ha using this
  refine ⟨∑ k ∈ Finset.univ.filter (fun k => k ∉ Set.range VIx.toF), N k * a k, fun s hs => ?_⟩
  rw [h.der_shift h' hz φ hs, sum_FIx, add_assoc, Finset.sum_mul]
  congr 2
  · exact Finset.sum_congr rfl fun k _ => by rw [hu _ _ (hv k)]
  · exact Finset.sum_congr rfl fun k hk => by rw [ha k (Finset.mem_filter.1 hk).2 s hs, mul_assoc]
end IsDef
end GlobalTheory.FlagTan
