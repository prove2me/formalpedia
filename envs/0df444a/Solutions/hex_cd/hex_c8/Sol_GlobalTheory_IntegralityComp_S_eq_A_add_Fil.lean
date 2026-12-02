-- Prove2me | solution 1 for GlobalTheory.IntegralityComp.S_eq_A_add_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:40:46.176663+00:00
-- url     : https://prove2.me/submissions/aecbdf2d-26c0-4556-af9b-ba95c0897751

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingEqIntegralAddEisensteinFiltrationStatement
import Definitions.hex_6c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemEisensteinFiltrationEqEisensteinPowMulDiscStatement
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputation
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_T_breuilRing_eq_integral_add_eisensteinFiltration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntegralityComp
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
namespace GlobalTheory.IntegralityComp
theorem _root_.solution {j : ℕ} (hj : j < l) {f : K⟦X⟧} (hf : f ∈ S O K e) :
    ∃ g ∈ A O K, ∃ φ ∈ Fil O K l e j, f = g + (φ : K⟦X⟧) := GlobalTheory.T.breuilRing_eq_integral_add_eisensteinFiltration O K l e j hj f hf
end GlobalTheory.IntegralityComp
