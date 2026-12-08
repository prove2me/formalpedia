-- Prove2me | solution 3 for GlobalTheory.TorsionZero.mem_subGrading
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:03:06.764374+00:00
-- url     : https://prove2.me/submissions/1b53033a-dea2-41d8-ab96-0da186758b47

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionZero
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
theorem solution {𝒜 : ℕ → Submodule K R} {N : ℕ} {T : Subalgebra K R} {e : ℕ} {y : T} :
    y ∈ subGrading 𝒜 N T e ↔ (y : R) ∈ 𝒜 (N * e) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
