-- Prove2me | solution 1 for GroundTheory.Global.reducePoint_pointMapRing_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:40.596486+00:00
-- url     : https://prove2.me/submissions/6e856e05-10ac-411e-985b-681a10eab012

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Theorems.hex_cf.hex_cf.Thm_GroundTheory_Global_pointCongr_pointCongr
import Theorems.hex_e0.hex_a6.Thm_GroundTheory_Global_pointMapRing_congr
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Global_reducePoint_pointMapRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing WeierstrassCurve GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField 𝒪) p] {g : 𝒪 →+* 𝒪}
variable [IsLocalHom g]
variable [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)] {G : K →+* K}
  (hG : G.comp (algebraMap 𝒪 K) = (algebraMap 𝒪 K).comp g)
include hG
namespace GroundTheory.Global
theorem _root_.solution (hg : ∀ x, residue 𝒪 (g x) = residue 𝒪 x ^ p)
    (P : (curveK K W).Point) :
    reducePoint K (W.map g) (pointCongr (map_curveK_eq K K hG W)
        (pointMapRing G (W.map (algebraMap 𝒪 K)) P)) =
      pointCongr (map_residue_eq_frobeniusTwist W p hg)
        (pointMapRing (frobenius (ResidueField 𝒪) p) (W.map (residue 𝒪)) (reducePoint K W P)) := by
  rw [reducePoint_pointMapRing K K hG W P,
    pointMapRing_congr (residueField_map_eq_frobenius p hg), pointCongr_pointCongr]
end GroundTheory.Global
