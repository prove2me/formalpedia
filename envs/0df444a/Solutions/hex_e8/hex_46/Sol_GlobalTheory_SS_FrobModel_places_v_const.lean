-- Prove2me | solution 1 for GlobalTheory.SS.FrobModel.places_v_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:29.766874+00:00
-- url     : https://prove2.me/submissions/6c91d136-7f91-4b88-9a6e-480e67a1bca2

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat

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
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.FrobModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
namespace GlobalTheory.SS.FrobModel
theorem _root_.solution {k K : Type} [Field k] [Field K] [Algebra k K] (P : Places k K) (i : P.I) (c : kˣ) :
    P.v i (Units.map (algebraMap k K : k →* K) c) = 0 := by
  have h1 : P.v i 1 = 0 := by have := P.v_mul i 1 1; rw [_root_.mul_one] at this; omega
  have h2 := P.v_mul i (Units.map (algebraMap k K : k →* K) c) (Units.map (algebraMap k K : k →* K) c⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, h1] at h2
  have h3 := (P.mem i (Units.map (algebraMap k K : k →* K) c)).1 (P.const i c)
  have h4 := (P.mem i (Units.map (algebraMap k K : k →* K) c⁻¹)).1 (P.const i (c⁻¹ : kˣ))
  omega
end GlobalTheory.SS.FrobModel
