-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.colC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:28:59.216619+00:00
-- url     : https://prove2.me/submissions/ac60855d-aad2-43d3-9d4b-7537b23c9ca0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_fc.hex_91.Thm_PositivityTheory_Rg_Ming_CoreX_near_id
import Theorems.hex_c4.hex_02.Thm_PositivityTheory_Rg_Ming_CoreX_idem_JJ
import Theorems.hex_99.hex_cc.Thm_PositivityTheory_Rg_Ming_CoreX_val_le_one_of_Lc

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
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjn : j ≤ n) (hjr : j ≤ r) {c : kˣ} (hc : valuation k (c : k) < 1)
    {x : Matrix (Fin n) (Fin r) k} (hL : Lc hjr c x) (v : Fin j → k) (γ : ValueGroupWithZero k) :
    (∀ i, valuation k (∑ a, v a * x i (Fin.castLE hjr a)) ≤ γ) ↔ ∀ a, valuation k (v a) ≤ γ := by
  constructor
  · intro h a
    refine near_id (fun a b => x (Fin.castLE hjn a) (Fin.castLE hjr b) -
      idem k r n j (Fin.castLE hjn a) (Fin.castLE hjr b)) (fun a b => (hL _ b).trans_lt hc) v γ ?_ a
    intro a
    have e1 : ∀ b, (x (Fin.castLE hjn a) (Fin.castLE hjr b) - idem k r n j (Fin.castLE hjn a) (Fin.castLE hjr b)) * v b
        = v b * x (Fin.castLE hjn a) (Fin.castLE hjr b) - (if a = b then v b else 0) := by
      intro b; rw [idem_JJ hjn hjr]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => e1 b), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simpa using h (Fin.castLE hjn a)
  · intro h i
    apply Valuation.map_sum_le
    intro a _
    rw [Valuation.map_mul]
    calc valuation k (v a) * valuation k (x i (Fin.castLE hjr a)) ≤ γ * 1 :=
          mul_le_mul' (h a) (val_le_one_of_Lc hjr hc hL i a)
      _ = γ := mul_one _
end PositivityTheory.Rg.Ming.CoreX
