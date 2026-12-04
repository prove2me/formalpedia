-- Prove2me | solution 1 for GlobalTheory.HermLB.icls_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:21:34.577688+00:00
-- url     : https://prove2.me/submissions/36e75e0d-677d-4c00-8c97-093970dc261d

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_72.hex_33.Thm_GlobalTheory_HermLB_isometric_pow_zero
import Theorems.hex_fe.hex_be.Thm_GlobalTheory_HermLB_isometric_pow_succ
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M N L' M' : HermLB p}
variable (L M N)
variable {L M N}
namespace GlobalTheory.HermLB
theorem _root_.solution (L : HermLB p) (m : ℕ) : (L.pow m).icls = m • L.icls := by
  induction m with
  | zero => rw [zero_nsmul]; exact icls_eq_iff.2 L.isometric_pow_zero
  | succ m ih => rw [succ_nsmul, ← ih]; exact icls_eq_iff.2 (L.isometric_pow_succ m)
end GlobalTheory.HermLB
