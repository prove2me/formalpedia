-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.near_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:19.178033+00:00
-- url     : https://prove2.me/submissions/b406064b-db3f-4e34-bb51-c3d24fe0c667

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_da.hex_de.Thm_PositivityTheory_Rg_Ming_CoreX_vmul_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution {j : ℕ} (E : Fin j → Fin j → k) (hE : ∀ a b, valuation k (E a b) < 1)
    (t : Fin j → k) (γ : ValueGroupWithZero k)
    (h : ∀ a, valuation k (t a + ∑ b, E a b * t b) ≤ γ) (a : Fin j) : valuation k (t a) ≤ γ := by
  by_contra hne
  push_neg at hne
  obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun b => valuation k (t b))
    ⟨a, Finset.mem_univ _⟩
  have hm : γ < valuation k (t a0) := hne.trans_le (ha0 a (Finset.mem_univ _))
  have hm0 : valuation k (t a0) ≠ 0 := (lt_of_le_of_lt zero_le' hm).ne'
  have hS : valuation k (∑ b, E a0 b * t b) < valuation k (t a0) := by
    apply Valuation.map_sum_lt _ hm0
    intro b _
    rw [Valuation.map_mul]
    calc valuation k (E a0 b) * valuation k (t b) ≤ valuation k (E a0 b) * valuation k (t a0) :=
          mul_le_mul' le_rfl (ha0 b (Finset.mem_univ _))
      _ < 1 * valuation k (t a0) := vmul_lt (hE a0 b) hm0
      _ = _ := one_mul _
  have he : t a0 = (t a0 + ∑ b, E a0 b * t b) + -∑ b, E a0 b * t b := by ring
  have h2 : valuation k (t a0) < valuation k (t a0) := by
    conv_lhs => rw [he]
    exact (valuation k).map_add_lt ((h a0).trans_lt hm) (by rw [Valuation.map_neg]; exact hS)
  exact lt_irrefl _ h2
end PositivityTheory.Rg.Ming.CoreX
