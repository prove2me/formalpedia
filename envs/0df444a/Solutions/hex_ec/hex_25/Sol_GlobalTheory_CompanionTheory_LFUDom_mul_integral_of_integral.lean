-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.mul_integral_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:04:57.289215+00:00
-- url     : https://prove2.me/submissions/e12e8bfe-9d16-45af-9707-86f797fbd050

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_73.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
theorem solution {F : Type} [Field F] [ValuativeRel F]
    (A : Matrix (Fin 2) (Fin 2) F) (X : Matrix (Fin 2) (Fin 3) F)
    (hA : ∀ i j, A i j ∈ 𝒪[F]) (hX : ∀ i j, X i j ∈ 𝒪[F]) :
    ∀ i j, (A * X) i j ∈ 𝒪[F] := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hX k j)
