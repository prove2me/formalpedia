-- Prove2me | solution 1 for BookProof.NavierStokesFlow.DiffHashimoto.nsDiffH_selfAdjoint_extension_unique
-- status  : ACCEPTED   (prove)
-- author  : @wamlart
-- created : 2026-09-13T20:05:33.423438+00:00
-- url     : https://prove2.me/submissions/341bd30d-f3f7-4845-ba75-a6cc3ee12b69

import Mathlib
import Definitions.hex_4a.hex_7b.Def_ChapterNavierStokesDiffFarisLavine
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
import Definitions.hex_4f.hex_ee.Def_ChapterNavierStokesDiffHashimoto
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Theorems.hex_d3.hex_ce.Thm_BookProof_NavierStokesFlow_DiffFarisLavine_nsDiffH_esa_of_farisLavine
set_option autoImplicit false

open Filter Topology MvPolynomial
open BookProof.FarisLavine BookProof.HashimotoShiftInvert BookProof.EsaClosure
open BookProof.HermiteGalerkin BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteRelative BookProof.NavierStokesFlow.DifferentialL2
open BookProof.NavierStokesFlow.DiffHashimoto
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution {Dom₁ Dom₂ : Submodule ℂ (L2d 3)}
    {G₁ : Dom₁ →ₗ[ℂ] L2d 3} {G₂ : Dom₂ →ₗ[ℂ] L2d 3}
    (h₁ : IsSelfAdjointExtension ((polyGaussCore (d := 3)).subtype.comp (nsDiffH A c)) G₁)
    (h₂ : IsSelfAdjointExtension ((polyGaussCore (d := 3)).subtype.comp (nsDiffH A c)) G₂) :
    Dom₁ = Dom₂ ∧ ∀ (x : L2d 3) (h : x ∈ Dom₁) (h' : x ∈ Dom₂), G₁ ⟨x, h⟩ = G₂ ⟨x, h'⟩ := by
  exact isSelfAdjointExtension_unique_of_esa (BookProof.NavierStokesFlow.DiffFarisLavine.nsDiffH_esa_of_farisLavine A c) h₁ h₂
#print axioms solution
