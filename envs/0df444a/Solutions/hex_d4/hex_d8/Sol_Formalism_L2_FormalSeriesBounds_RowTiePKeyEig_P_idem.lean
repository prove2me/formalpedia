-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.P_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:37.719404+00:00
-- url     : https://prove2.me/submissions/804f8706-6008-4639-8518-dd36200a60fa

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Theorems.hex_79.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_sub
import Theorems.hex_e8.hex_36.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_mul
import Theorems.hex_32.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_MT_unique
import Theorems.hex_5e.hex_22.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_IntM_mul
import Theorems.hex_a6.hex_29.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_ge_lpow
import Theorems.hex_43.hex_71.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_hPT
import Theorems.hex_8d.hex_dd.Thm_P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___natmul_35daa35c73a2
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_37.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_sub
import Theorems.hex_fc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_unique
import Theorems.hex_49.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_sub
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
theorem _root_.solution : K.P * K.P = K.P := by
  obtain ⟨y, hy⟩ := K.ε_idem
  have hd : ((V.l : ℕ) : O) ∣ K.ε ^ 2 - K.ε := ⟨y, by rw [pow_two]; exact hy⟩
  have hk : ∀ k : ℕ, ∃ z : O,
      (K.ε ^ 2) ^ V.l ^ k - K.ε ^ V.l ^ k = ((V.l ^ (k + 1) : ℕ) : O) * z := by
    intro k
    obtain ⟨z, hz⟩ := dvd_sub_pow_of_dvd_sub hd k
    exact ⟨z, by rw [hz, Nat.cast_pow]⟩
  choose z hz using hk
  have e : ∀ k, K.ρ (K.ε ^ V.l ^ k) * K.ρ (K.ε ^ V.l ^ k) - K.ρ (K.ε ^ V.l ^ k) =
      ((V.l ^ (k + 1) : ℕ) : C) • K.ρ (z k) := by
    intro k
    rw [← ρ_natmul K, ← hz k, map_sub, pow_right_comm, pow_two, map_mul]
  have h1 : MT V (fun k => K.ρ (K.ε ^ V.l ^ k) * K.ρ (K.ε ^ V.l ^ k) - K.ρ (K.ε ^ V.l ^ k))
      (K.P * K.P - K.P) := ((hPT K).mul (hPT K)).sub (hPT K)
  have h0 : MT V (fun k => K.ρ (K.ε ^ V.l ^ k) * K.ρ (K.ε ^ V.l ^ k) - K.ρ (K.ε ^ V.l ^ k)) 0 := by
    intro i j w
    refine ⟨⌈w⌉₊, fun k hk => ?_⟩
    show (w : WithTop ℝ) ≤ V.v ((0 : Matrix (Fin n) (Fin n) C) i j -
      (K.ρ (K.ε ^ V.l ^ k) * K.ρ (K.ε ^ V.l ^ k) - K.ρ (K.ε ^ V.l ^ k)) i j)
    rw [e k, Matrix.zero_apply, zero_sub, AddValuation.map_neg, Matrix.smul_apply, smul_eq_mul,
      AddValuation.map_mul]
    have h2 : (((k + 1 : ℕ) : ℝ) : WithTop ℝ) ≤ V.v (((V.l ^ (k + 1) : ℕ) : C)) := by
      have := ge_lpow (V := V) (k + 1)
      rw [Nat.cast_pow]
      exact this
    have h3 : ((0 : ℝ) : WithTop ℝ) ≤ V.v (K.ρ (z k) i j) := K.ρ_int _ i j
    have h4r : w ≤ ((k + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil w).trans (by exact_mod_cast (by omega : ⌈w⌉₊ ≤ k + 1))
    have h4 : (w : WithTop ℝ) ≤ (((k + 1 : ℕ) : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr h4r
    calc (w : WithTop ℝ) ≤ (((k + 1 : ℕ) : ℝ) : WithTop ℝ) := h4
      _ = (((k + 1 : ℕ) : ℝ) : WithTop ℝ) + ((0 : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_zero, add_zero]
      _ ≤ _ := add_le_add h2 h3
  exact sub_eq_zero.mp (h1.unique h0)
end Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
