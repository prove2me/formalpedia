-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionOnChart.zloc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:56.638991+00:00
-- url     : https://prove2.me/submissions/06551c50-942d-4fd4-9fb2-3432abdd0cc6

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
import Theorems.hex_5b.hex_40.Thm_PositivityTheory_Xgn_FunctionOnChart_inv_mem_range
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionOnChart
variable {Ω : Type} [Field Ω] {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
namespace PositivityTheory.Xgn.FunctionOnChart
theorem _root_.solution [CharZero Ω] (p : ℕ) [Fact p.Prime] (hp : (p : A) ∈ m) (z : zloc Ω p) :
    ∃ u : O, algebraMap O Ω u = (z : Ω) := by
  obtain ⟨x, a, b, hb, rfl⟩ := z
  have hbm : (b : A) ∉ m := by
    intro h
    have hc : IsCoprime (p : ℤ) (b : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hb)
    obtain ⟨u, v, huv⟩ := hc
    have h1 : (u : A) * (p : A) + (v : A) * (b : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) huv
    exact (‹m.IsPrime›).ne_top ((Ideal.eq_top_iff_one m).2
      (h1 ▸ m.add_mem (m.mul_mem_left _ hp) (m.mul_mem_left _ h)))
  obtain ⟨-, u, hu⟩ := inv_mem_range (Ω := Ω) m O hbm
  refine ⟨(a : O) * u, ?_⟩
  rw [map_mul, hu, map_intCast, map_natCast]
  exact (div_eq_mul_inv _ _).symm
end PositivityTheory.Xgn.FunctionOnChart
