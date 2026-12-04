-- Prove2me | Theorems.hex_27.hex_f1.Thm_GlobalTheory_ArInt_isometric_comb_congr
-- name    : GlobalTheory.ArInt.isometric_comb_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:53:14.783111+00:00
-- url     : https://prove2.me/theorems/27f14121-2244-5110-98a1-3b5b0ea4d47e
-- title:
--   Ar Int: isometric comb congr
-- statement:
--   The Ar Int construction uses the isometric comb congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L363-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialIsomClassInt.lean#L363-L365

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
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
open GlobalTheory.ArInt
open HermLB
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.ArInt.isometric_comb_congr {L M : ι → HermLB p} (h : ∀ i, (L i).Isometric (M i)) (n : ι → ℤ) :
    (comb L n).Isometric (comb M n) := by sorry
