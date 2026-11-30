-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CupdR.cup_bilinear_filtered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:58:06.636033+00:00
-- url     : https://prove2.me/submissions/73855b7a-31e8-47e6-8064-61b7adf9ab96

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductRespectsHodgeFiltration
import Theorems.hex_05.hex_22.Thm_GlobalTheory_CompanionTheory_CupdR_dividedPowerFiltration_mul
import Theorems.hex_70.hex_d9.Thm_GlobalTheory_CompanionTheory_CupdR_term_mem
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupdR
namespace GlobalTheory.CompanionTheory.CupdR
theorem _root_.solution {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (i j : ℕ) :
    (∃ b : HdR q i →ₗ[K] HdR q j →ₗ[K] HdR q (i + j), ∀ x y, b x y = cupK q rfl x y) ∧
    ∀ r s, ∀ x ∈ FilR q i r, ∀ y ∈ FilR q j s, cupK q rfl x y ∈ FilR q (i + j) (r + s) := by
  refine ⟨CrystallineSemistableComparison.P.cup_bilin (CH.mulP (thA (smFun X q))) (rfl : i + j = i + j), ?_⟩
  rintro r s x ⟨z, rfl, hz⟩ y ⟨w, rfl, hw⟩
  obtain ⟨hc, e⟩ := CrystallineSemistableComparison.P.cup_cls (CH.mulP (thA (smFun X q))) (rfl : i + j = i + j) z.1 w.1 z.2 w.2
  refine ⟨⟨_, hc⟩, e.symm, fun t => ?_⟩
  exact dividedPowerFiltration_mul _ r s (Ideal.mul_mem_mul
    (term_mem t z.1 hz (CH.front rfl) (CH.front_mono rfl)) (term_mem t w.1 hw (CH.back rfl) (CH.back_mono rfl)))
end GlobalTheory.CompanionTheory.CupdR
