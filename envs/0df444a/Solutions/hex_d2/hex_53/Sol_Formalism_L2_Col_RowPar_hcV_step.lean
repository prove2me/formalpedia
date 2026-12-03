-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.hcV_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:46.871385+00:00
-- url     : https://prove2.me/submissions/a31e5e1f-de7a-4701-ad78-c1b3c84891b9

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_5c.hex_de.Thm_Formalism_L2_Col_RowPar_vb_hi
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_26.hex_fc.Thm_Formalism_L2_Col_RowPar_gap_eb
import Theorems.hex_de.hex_b1.Thm_Formalism_L2_Col_RowPar_b_step
import Theorems.hex_75.hex_7b.Thm_Formalism_L2_Col_RowPar_vb_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) {n : ℕ} (hn : n + 1 < R.nV) :
    (of P).hcV j (n + 1) + 1 ≤ (of P).hcV j n := by
  have hk3 := R.m_add_three_le_k
  have ht1 : 1 ≤ R.t := by have := R.rank_add_five_le; omega
  have hp : pOf R j = R.k + j - 1 := rfl
  have hnV : R.nV = R.k + R.m - 1 + R.t := rfl
  rw [hnV] at hn
  unfold RowPar.hcV
  rcases lt_or_ge (n + 1) (pOf R j) with a1 | a1
  · rw [if_pos a1, if_pos (by omega : n < pOf R j)]
    exact vb_step P (n := n) (by omega)
  · rcases lt_or_ge n (pOf R j) with a2 | a2
    · rw [if_neg (by omega : ¬ n + 1 < pOf R j), if_pos (by omega : n + 1 < pOf R j + R.t), if_pos a2,
        vb_hi P (n := n) (by omega), show n - (R.k - 1) = j - 1 by omega,
        show n + 1 - pOf R j = 0 by omega]
      have hg := gap_be P (c := j - 1) (by omega)
      push_cast
      linarith
    · rcases lt_or_ge (n + 1) (pOf R j + R.t) with a3 | a3
      · rw [if_neg (by omega : ¬ n + 1 < pOf R j), if_pos a3, if_neg (by omega : ¬ n < pOf R j),
          if_pos (by omega : n < pOf R j + R.t), show n + 1 - pOf R j = (n - pOf R j) + 1 by omega]
        push_cast
        linarith
      · rcases lt_or_ge n (pOf R j + R.t) with a4 | a4
        · rw [if_neg (by omega : ¬ n + 1 < pOf R j), if_neg (by omega : ¬ n + 1 < pOf R j + R.t),
            if_neg (by omega : ¬ n < pOf R j), if_pos a4,
            show j + (n + 1 - (pOf R j + R.t)) = (j - 1) + 1 by omega,
            show n - pOf R j = R.t - 1 by omega, Nat.cast_sub (by omega : 1 ≤ R.t)]
          have hg := gap_eb P (c := j - 1) (by omega)
          push_cast
          linarith
        · rw [if_neg (by omega : ¬ n + 1 < pOf R j), if_neg (by omega : ¬ n + 1 < pOf R j + R.t),
            if_neg (by omega : ¬ n < pOf R j), if_neg (by omega : ¬ n < pOf R j + R.t),
            show j + (n + 1 - (pOf R j + R.t)) = (j + (n - (pOf R j + R.t))) + 1 by omega]
          have hg := b_step P (c := j + (n - (pOf R j + R.t))) (by omega)
          linarith
end Formalism.L2.Col.RowPar
