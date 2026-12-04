-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.MemVan.killedIn_component_mul_of_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:21:42.262734+00:00
-- url     : https://prove2.me/submissions/4bac731d-a9cb-4701-844e-810e1b61d9d5

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Theorems.hex_2c.hex_0d.Thm_GlobalTheory_CompanionTheory_GE_MemVan_killedIn_zero
import Theorems.hex_c3.hex_be.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_mul
import Theorems.hex_8e.hex_40.Thm_GlobalTheory_CompanionTheory_GE_MemVan_KilledIn_sum
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.MemVan
variable {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N)
variable {φ}
namespace GlobalTheory.CompanionTheory.GE.MemVan
theorem _root_.solution {d : ℕ} {a h : MvPolynomial (Fin (N + 1)) R}
    (ha : a.IsHomogeneous d) (hh : ∀ n, KilledIn φ n (homogeneousComponent n h)) (n : ℕ) :
    KilledIn φ n (homogeneousComponent n (a * h)) := by
  have hsum : a * h = ∑ m ∈ Finset.range (h.totalDegree + 1), a * homogeneousComponent m h := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  rw [hsum, map_sum]
  refine KilledIn.sum _ _ fun m _ => ?_
  rw [homogeneousComponent_of_mem
    ((mem_homogeneousSubmodule _ _).2 (ha.mul (homogeneousComponent_isHomogeneous m h)))]
  split_ifs with hnm
  · subst hnm
    exact KilledIn.mul ha (hh m)
  · exact killedIn_zero φ n
end GlobalTheory.CompanionTheory.GE.MemVan
