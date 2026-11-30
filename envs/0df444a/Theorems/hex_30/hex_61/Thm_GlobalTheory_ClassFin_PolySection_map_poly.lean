-- Prove2me | Theorems.hex_30.hex_61.Thm_GlobalTheory_ClassFin_PolySection_map_poly
-- name    : GlobalTheory.ClassFin.PolySection.map_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:36.58567+00:00
-- url     : https://prove2.me/theorems/30613e8e-c086-5604-8ffb-21565d77ea51
-- title:
--   Poly Section: map poly
-- statement:
--   The Poly Section construction uses the map poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPolynomialSectionBlockDiagonalRational.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPolynomialSectionBlockDiagonalRational.lean#L46-L50

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_53.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalMapStatement
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.PolySection
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ClassFin.PolySection.map_poly {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (b : ι → ι → MvPolynomial (ι × ι) ℚ) (x : Matrix ι ι R) :
    φ.mapMatrix (Matrix.of fun i j => ev (b i j) x) = Matrix.of fun i j => ev (b i j) (φ.mapMatrix x) := by sorry
