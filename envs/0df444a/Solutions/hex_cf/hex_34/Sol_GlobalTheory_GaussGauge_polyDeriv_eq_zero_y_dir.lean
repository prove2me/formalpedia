-- Prove2me | solution 1 for GlobalTheory.GaussGauge.polyDeriv_eq_zero_y_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:37.459631+00:00
-- url     : https://prove2.me/submissions/1722ef4d-6ec8-4146-b503-317429a89ff5

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Theorems.hex_93.hex_d9.Thm_GlobalTheory_GaussGauge_eventually_fderiv_eq_zero_of_invariant
import Theorems.hex_a5.hex_de.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_y_of_fderiv
import Theorems.hex_9e.hex_66.Thm_GlobalTheory_GaussGauge_eq_zero_of_last_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
    {P : Poly ℂ T p q κ} (hP : P ∈ minorSpan κ c c') {t : T} {i : Fin q} (hi : i.val + 1 = q)
    (hc : 1 ≤ c' t i) {v : Fin q → ℂ} (hv0 : v ≠ 0) (u : Var T p q κ → W) {G : W → ℂ}
    (hG : AnalyticAt ℂ G 0)
    (hinv : ∀ k (w : W) (s : ℂ), G (w + s • ∑ a, v a • u (yVar t a k)) = G w) :
    polyDeriv P u G 0 = 0 :=
  polyDeriv_eq_zero_y_of_fderiv hP hc hv0 (eq_zero_of_last_lt hi v) u hG fun k =>
    eventually_fderiv_eq_zero_of_invariant hG (hinv k)
end GlobalTheory.GaussGauge
