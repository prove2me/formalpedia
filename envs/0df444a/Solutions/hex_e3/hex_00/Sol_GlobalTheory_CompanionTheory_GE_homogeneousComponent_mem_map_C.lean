-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.homogeneousComponent_mem_map_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:19:01.710653+00:00
-- url     : https://prove2.me/submissions/09ffe22f-a728-4e3d-bdae-c8040e600a14

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {K : Ideal R} {d : ℕ} {v : MvPolynomial (Fin (N + 1)) R}
    (hv : v ∈ K.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) :
    homogeneousComponent d v ∈ K.map (C : R →+* MvPolynomial (Fin (N + 1)) R) := by
  rw [mem_map_C_iff] at hv ⊢
  intro m
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hv m
  · exact zero_mem _
end GlobalTheory.CompanionTheory.GE
