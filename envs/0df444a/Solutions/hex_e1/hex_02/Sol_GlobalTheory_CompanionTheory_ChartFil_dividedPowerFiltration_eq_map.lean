-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartFil.dividedPowerFiltration_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:58.716742+00:00
-- url     : https://prove2.me/submissions/bd18ab36-736f-4159-9e84-565303996621

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Theorems.hex_d1.hex_f1.Thm_GlobalTheory_CompanionTheory_ChartFil_dividedPowerFiltration_anti
import Theorems.hex_50.hex_7c.Thm_GlobalTheory_CompanionTheory_ChartFil_one_mem_pdP_zero
import Theorems.hex_4f.hex_de.Thm_GlobalTheory_CompanionTheory_ChartFil_mul_mem_map
import Theorems.hex_dc.hex_b6.Thm_GlobalTheory_CompanionTheory_ChartFil_dpow_mem_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartFil
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace GlobalTheory.CompanionTheory.ChartFil
theorem _root_.solution (γ : DividedPowers I) (δ : DividedPowers J) (i : R →+* B) (hi : IsDPMorphism γ δ i)
    (hJ : J = I.map i) (r : ℕ) : pdP δ r = (pdP γ r).map i := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => dividedPowerFiltration_map hi r hx)
  rintro _ ⟨l, hl, hr, rfl⟩
  have key : ∀ l : List (ℕ × B), (∀ q ∈ l, q.2 ∈ J) →
      (l.map fun q => δ.dpow q.1 q.2).prod ∈ (pdP γ (l.map Prod.fst).sum).map i := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [← map_one i]
      exact Ideal.mem_map_of_mem i (one_mem_pdP_zero γ)
    | cons a t ih =>
      intro h
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact mul_mem_map γ i _ _ (dpow_mem_map γ δ i hi hJ (h a (by simp)) _)
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact Ideal.map_mono (dividedPowerFiltration_anti γ hr) (key l hl)
end GlobalTheory.CompanionTheory.ChartFil
