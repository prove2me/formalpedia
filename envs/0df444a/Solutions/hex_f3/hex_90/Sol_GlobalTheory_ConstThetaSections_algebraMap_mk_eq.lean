-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.algebraMap_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:49:40.039475+00:00
-- url     : https://prove2.me/submissions/4d37310b-ef16-4f8b-a2df-e0e1cc5717d9

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_93.hex_02.Thm_GlobalTheory_AnArc_coeff_FSum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (A : AnArc O) (j : ℕ) [NeZero j] (α : A.X)
    (th : (Fin A.gB → ℂ) → ℂ) (v : A.V) {m : ℕ} (hm : ∀ mu, 0 ≤ (m : ℤ) + A.exponent j α mu) :
    algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (PowerSeries.mk fun k => ∑ mu ∈ A.level j α ((k : ℤ) - m), A.term j α th mu v) =
      HahnSeries.single (m : ℤ) (1 : ℂ) * A.FSum j α th v := by
  ext n
  rw [HahnSeries.coeff_single_mul, _root_.one_mul, AnArc.coeff_FSum, LaurentSeries.coe_algebraMap,
    PowerSeries.coeff_coe]
  split_ifs with hn
  · refine (Finset.sum_eq_zero fun mu hmu => ?_).symm
    have := hm mu
    rw [A.mem_level.1 hmu] at this
    omega
  · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hn)]
end GlobalTheory.ConstThetaSections
