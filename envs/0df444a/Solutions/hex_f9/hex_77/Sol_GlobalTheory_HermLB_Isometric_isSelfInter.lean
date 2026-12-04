-- Prove2me | solution 1 for GlobalTheory.HermLB.Isometric.isSelfInter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:10.587368+00:00
-- url     : https://prove2.me/submissions/5ff8566b-fca7-4305-b6e5-37e8f058c57b

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_8a.hex_16.Thm_GlobalTheory_HermLB_Isometric_isArithHeight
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
variable {L M : HermLB p} {D : ℕ}
namespace GlobalTheory.HermLB
namespace Isometric
theorem _root_.solution [IsIntegral X] (hX : IsArithVar p D) (e : L.Isometric M) {a : ℝ}
    (H : L.IsSelfInter a) : M.IsSelfInter a :=
  have ⟨h, H₁, H₂⟩ := H
  ⟨h, e.isArithHeight hX H₁, H₂⟩
end Isometric
end GlobalTheory.HermLB
