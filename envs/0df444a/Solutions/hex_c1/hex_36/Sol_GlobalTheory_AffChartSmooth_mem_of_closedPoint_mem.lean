-- Prove2me | solution 1 for GlobalTheory.AffChartSmooth.mem_of_closedPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:13:10.259482+00:00
-- url     : https://prove2.me/submissions/5a753ecc-1cbe-4dbe-9d63-3be84a61fb05

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_59.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLocalFactorization
import Theorems.hex_6d.hex_bc.Thm_GlobalTheory_DimCut_le_iff_specializes
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
open GlobalTheory GlobalTheory.AffChartSmooth
namespace GlobalTheory.AffChartSmooth
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {U : Set (Sp R)}
    (hU : IsOpen U) (h : IsLocalRing.closedPoint R ∈ U) (x : Sp R) : x ∈ U := by
  have hx : (x : PrimeSpectrum R) ⤳ IsLocalRing.closedPoint R :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (IsLocalRing.le_maximalIdeal x.2.ne_top)
  exact hx.mem_open hU h
end GlobalTheory.AffChartSmooth
