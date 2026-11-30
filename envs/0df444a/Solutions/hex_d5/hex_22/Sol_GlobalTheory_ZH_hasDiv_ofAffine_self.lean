-- Prove2me | solution 1 for GlobalTheory.ZH.hasDiv_ofAffine_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:55:35.687317+00:00
-- url     : https://prove2.me/submissions/d2ea1693-7c0b-4018-87f3-7d9872d5b830

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_c3.hex_f4.Thm_GlobalTheory_ZH_mem_O_or_inv_mem_O

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
namespace GlobalTheory.ZH
theorem _root_.solution {J : Type} [Finite J] {t : J → Ω} (ht : t ≠ 0) : (RatModel.ofAffine o Ω o).HasDiv t := by
  intro z
  let V := ValuationSubring.ofSubring ((RatModel.ofAffine o Ω o).O z).toSubring (mem_O_or_inv_mem_O o Ω z)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 ht
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => V.valuation (t j)
  have hpos : 0 < V.valuation (t i) := ((Valuation.pos_iff _).2 hj₀).trans_le (hi j₀)
  refine ⟨i, (Valuation.pos_iff _).1 hpos, fun j => (V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, div_le_one₀ hpos]
  exact hi j
end GlobalTheory.ZH
