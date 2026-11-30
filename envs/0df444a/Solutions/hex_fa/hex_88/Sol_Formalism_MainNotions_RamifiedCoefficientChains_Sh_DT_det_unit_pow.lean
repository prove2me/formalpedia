-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.det_unit_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:12:22.852532+00:00
-- url     : https://prove2.me/submissions/44ffd0d1-1550-4362-bdce-dfc2e531378a

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_order_X_pow_mul_of
import Theorems.hex_06.hex_45.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_levA_Yp
import Theorems.hex_8c.hex_2f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_yp_pow_dvd
import Theorems.hex_dd.hex_48.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_Yp_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution [IsDomain O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hinj : Function.Injective (algebraMap O LL)) (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (hR : BT.Ring9 W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (i : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (g g' : PowerSeries O) (Kx : ℕ) (hgg : g * g' = Yp PD O ^ Kx) :
    ∃ (u : PowerSeries O) (w : ℕ), IsUnit u ∧ g = u * Yp PD O ^ w ∧
      (levA W hR i ζ g).order = w := by
  obtain ⟨u, hu, hY⟩ := levA_Yp W hR hA i ζ hζ
  have hu0 : constantCoeff u ≠ 0 := fun h0 =>
    (PowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero h0
  have hlev : levA W hR i ζ g * levA W hR i ζ g' = X ^ Kx * u ^ Kx := by
    rw [← map_mul, hgg, map_pow, hY, mul_pow, mul_comm]
  have hord : (levA W hR i ζ g).order + (levA W hR i ζ g').order = Kx := by
    rw [← PowerSeries.order_mul, hlev, order_X_pow_mul_of]
    rw [map_pow]; exact pow_ne_zero _ hu0
  have hfin : (levA W hR i ζ g).order ≠ ⊤ := by
    intro h; rw [h, top_add] at hord; exact ENat.top_ne_natCast _ hord
  have hfin' : (levA W hR i ζ g').order ≠ ⊤ := by
    intro h; rw [h, add_top] at hord; exact ENat.top_ne_natCast _ hord
  set w := (levA W hR i ζ g).order.toNat with hw
  set w' := (levA W hR i ζ g').order.toNat with hw'
  have hwe : (levA W hR i ζ g).order = w := (ENat.natCast_toNat hfin).symm
  have hwe' : (levA W hR i ζ g').order = w' := (ENat.natCast_toNat hfin').symm
  have hsum : w + w' = Kx := by
    rw [hwe, hwe'] at hord; exact_mod_cast hord
  obtain ⟨h, hh⟩ := yp_pow_dvd W hinj hpm hR hA i ζ hζ g w (by rw [hw]; exact PowerSeries.X_pow_order_dvd)
  obtain ⟨h', hh'⟩ := yp_pow_dvd W hinj hpm hR hA i ζ hζ g' w' (by rw [hw']; exact PowerSeries.X_pow_order_dvd)
  have hone : h * h' = 1 := by
    have e1 : Yp PD O ^ Kx * (h * h') = Yp PD O ^ Kx * 1 := by
      calc Yp PD O ^ Kx * (h * h') = (Yp PD O ^ w * h) * (Yp PD O ^ w' * h') := by
            rw [← hsum, pow_add]; ring
        _ = g * g' := by rw [← hh, ← hh']
        _ = Yp PD O ^ Kx * 1 := by rw [hgg, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ Yp_ne_zero) e1
  exact ⟨h, w, IsUnit.of_mul_eq_one _ hone, by rw [hh]; ring, hwe⟩
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
