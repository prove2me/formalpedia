-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgHC_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:33:25.854626+00:00
-- url     : https://prove2.me/submissions/cb159bc6-a156-47ec-b1e5-049caf3ca416

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_f2.hex_cf.Thm_Formalism_L2_Col_RowPar_bAt_int
import Theorems.hex_a2.hex_8a.Thm_Formalism_L2_Col_RowPar_eAt_int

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
theorem _root_.solution (n : ℕ) : ∃ z : ℤ, (of P).sgHC n = z := by
  obtain ⟨a, ha⟩ := R.m_even
  obtain ⟨s, hs⟩ := R.t_odd
  have hsh : ((R.m : ℚ) * ((R.t : ℚ) + 1)) / 2 = ((a * (R.t + 1) : ℕ) : ℚ) := by
    rw [ha]; push_cast; ring
  have hth : ((R.t : ℚ) - 1) / 2 = (s : ℚ) := by
    rw [hs]; push_cast; ring
  unfold RowPar.sgHC
  rw [hsh]
  split_ifs with h1 h2
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, (of P).v ⟨n, h1⟩ = z := P.v_int ⟨n, h1⟩
    exact ⟨((a * (R.t + 1) : ℕ) : ℤ) + z, by rw [hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := bAt_int P ((n - (R.k - 1)) / (R.t + 1))
    exact ⟨((a * (R.t + 1) : ℕ) : ℤ) - z, by rw [hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := eAt_int P ((n - (R.k - 1)) / (R.t + 1))
    rw [hth, hz]
    generalize (n - (R.k - 1)) % (R.t + 1) = r
    exact ⟨((a * (R.t + 1) : ℕ) : ℤ) - z + (s : ℤ) - (r : ℤ) + 1, by push_cast; ring⟩
end Formalism.L2.Col.RowPar
