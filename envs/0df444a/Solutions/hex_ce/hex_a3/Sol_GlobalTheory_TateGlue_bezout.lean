-- Prove2me | solution 1 for GlobalTheory.TateGlue.bezout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:04:03.461468+00:00
-- url     : https://prove2.me/submissions/6fcd5377-765d-4fb0-83b6-c32a6f749ed4

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {N P : ℕ} (h : N.Coprime P) : (N : ℤ) * N.gcdA P + (P : ℤ) * N.gcdB P = 1 := by
  rw [← Nat.gcd_eq_gcd_ab, h.gcd_eq_one]; rfl
end GlobalTheory.TateGlue
