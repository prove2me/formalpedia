-- Prove2me | solution 1 for Formalism.L2.Col.lamOf_wtN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:59.613526+00:00
-- url     : https://prove2.me/submissions/33c64eab-4263-4786-a08c-75847b2c5f02

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_e6.hex_8b.Thm_Formalism_L2_Col_wG_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
namespace Formalism.L2.Col
theorem _root_.solution {R : Ranks} (P : HCParam R) {j : ℕ} (hj : j ≤ R.m) (i : Fin (R.N j)) :
    ((Examples₂.lamOf P j).w i : ℚ) = Examples₂.wtN P i.1 := by
  have hint : ∃ z : ℤ, Examples₂.wtQ P j hj i = z := by
    unfold Examples₂.wtQ
    split_ifs with h
    · obtain ⟨z, hz⟩ := (P).u_half ⟨i.1, h⟩
      obtain ⟨a, ha⟩ := R.k_even
      have hk : (R.k : ℚ) = a + a := by exact_mod_cast ha
      refine ⟨z - a + 1 + ((i.1 : ℕ) : ℤ), ?_⟩
      simp only [hcToWeightQ, rhoVec, Fin.val_mk]
      rw [hz, hk]
      push_cast
      ring
    · obtain ⟨e, he⟩ := (P).e_int ⟨(i.1 - R.k) / (R.t + 1), R.blk_lt hj i h⟩
      obtain ⟨y, hy⟩ := wG_int R e ((i.1 - R.k) / (R.t + 1) + 1)
      exact ⟨-y, by rw [he, hy]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hint
  unfold Examples₂.lamOf
  rw [dif_pos hj]
  show ((⌊Examples₂.wtQ P j hj i⌋ : ℤ) : ℚ) = _
  rw [hz, Int.floor_intCast, ← hz]
  unfold Examples₂.wtQ Examples₂.wtN
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (R.blk_lt hj i h1) h2
end Formalism.L2.Col
