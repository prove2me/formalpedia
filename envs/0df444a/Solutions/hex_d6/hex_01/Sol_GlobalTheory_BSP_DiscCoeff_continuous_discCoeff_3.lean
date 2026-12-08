-- Prove2me | solution 3 for GlobalTheory.BSP.DiscCoeff.continuous_discCoeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:18:02.309278+00:00
-- url     : https://prove2.me/submissions/78988466-3618-48fa-aa5d-8d2f1ee805a3

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscCoeff
variable {l : ℕ}
variable (l) {A S : Type} [CommRing A] [CommRing S] (s : S →+* A) (u : S) (ρ : ℝ≥0) (c : A →+ S)
variable {l s u ρ c}
variable (hc : ∀ a x, c (s a * x) = a * c x)
include hc
variable (l s u ρ c)
variable {l s u ρ c}
theorem solution : Continuous (discCoeff l s u ρ c hc) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold discCoeff; first | fun_prop | continuity | measurability | simp_all | aesop)
