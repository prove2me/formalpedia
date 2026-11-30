-- Prove2me | solution 1 for GroundTheory.Global.hasSum_divisorSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:35:02.684369+00:00
-- url     : https://prove2.me/submissions/fc14d2ea-6cda-4d80-af53-8096992121a5

import Mathlib
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
import Theorems.hex_85.hex_ca.Thm_GroundTheory_Global_mem_idealDivisors
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_1b.hex_e8.Thm_GroundTheory_Global_neg_ne_zero_of_one_lt_re
import Theorems.hex_95.hex_7e.Thm_GroundTheory_Global_summable_norm_mul_cpow
import Theorems.hex_ed.hex_82.Thm_GroundTheory_Global_HeckeCharacter_LFunction_one
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_da.hex_19.Thm_GroundTheory_Global_HeckeCharacter_coeff_one
import Theorems.hex_bc.hex_51.Thm_GroundTheory_Global_HeckeCharacter_hasSum_LFunction
import Theorems.hex_52.hex_0a.Thm_GroundTheory_Global_HeckeCharacter_summable_norm_coeff_mul_cpow
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply


attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.divisorSum_bot

set_option autoImplicit false
open NumberField Ideal Complex Filter Topology
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {ψ : Ideal (𝓞 K) → ℝ} (hψb : ∀ A, |ψ A| ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ (divisorSum ψ I : ℂ) * (absNorm I : ℂ) ^ (-s))
      ((∑' J, (ψ J : ℂ) * (absNorm J : ℂ) ^ (-s)) * dedekindZeta K s) := by
  have hs0 := neg_ne_zero_of_one_lt_re hs
  set f : Ideal (𝓞 K) → ℂ := fun J ↦ (ψ J : ℂ) * (absNorm J : ℂ) ^ (-s) with hf_def
  set g : Ideal (𝓞 K) → ℂ := fun J ↦ (1 : HeckeCharacter K).coeff J * (absNorm J : ℂ) ^ (-s)
    with hg_def
  have hf := summable_norm_mul_cpow hψb hs
  have hg := (1 : HeckeCharacter K).summable_norm_coeff_mul_cpow hs
  have hζ : dedekindZeta K s = ∑' J, g J := by
    rw [← HeckeCharacter.LFunction_one]
    exact ((1 : HeckeCharacter K).hasSum_LFunction hs).tsum_eq.symm
  rw [hζ, tsum_mul_tsum_of_summable_norm hf hg]
  set F : Ideal (𝓞 K) × Ideal (𝓞 K) → ℂ := fun p ↦ f p.1 * g p.2 with hF_def
  have hF : Summable F := summable_mul_of_summable_norm hf hg
  let e := Equiv.sigmaFiberEquiv (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2)
  have h1 : HasSum (F ∘ e) (∑' p, F p) := e.hasSum_iff.2 hF.hasSum
  have h2 := h1.sigma fun I ↦ ((e.summable_iff.2 hF).sigma_factor I).hasSum
  convert h2 using 1
  funext I
  by_cases hI : I = ⊥
  · subst hI
    rw [divisorSum_bot, ofReal_zero, zero_mul]
    symm
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hq : q.1.1 * q.1.2 = ⊥ := q.2
    change f q.1.1 * g q.1.2 = 0
    rcases Ideal.mul_eq_bot.1 hq with h | h
    · simp [hf_def, h, zero_cpow hs0]
    · simp [hg_def, h]

  have hdvd : ∀ J : {J // J ∈ idealDivisors I}, J.1 ∣ I := fun J ↦
    Ideal.dvd_iff_le.2 ((mem_idealDivisors hI).1 J.2)
  have hfib : ∀ q : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = I},
      q.1.1 ∈ idealDivisors I := fun q ↦ by
    rw [mem_idealDivisors hI]
    calc I = q.1.1 * q.1.2 := q.2.symm
      _ ≤ q.1.1 := Ideal.mul_le_left
  have hne : ∀ q : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = I},
      q.1.1 ≠ ⊥ ∧ q.1.2 ≠ ⊥ := fun q ↦ by
    have h := q.2
    constructor <;> intro h0 <;> apply hI <;> rw [← h, h0] <;> simp
  let eqv : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = I} ≃ {J // J ∈ idealDivisors I} :=
    { toFun := fun q ↦ ⟨q.1.1, hfib q⟩
      invFun := fun J ↦ ⟨(J.1, (hdvd J).choose), (hdvd J).choose_spec.symm⟩
      left_inv := fun q ↦ by
        refine Subtype.ext (Prod.ext rfl ?_)
        have h1 : I = q.1.1 * (hdvd ⟨q.1.1, hfib q⟩).choose := (hdvd ⟨q.1.1, hfib q⟩).choose_spec
        exact mul_left_cancel₀ (hne q).1 (h1.symm.trans q.2.symm)
      right_inv := fun J ↦ rfl }
  have hterm : ∀ q : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = I},
      (F ∘ e) ⟨I, q⟩ = (ψ (eqv q).1 : ℂ) * (absNorm I : ℂ) ^ (-s) := fun q ↦ by
    change f q.1.1 * g q.1.2 = (ψ q.1.1 : ℂ) * (absNorm I : ℂ) ^ (-s)
    rw [hf_def, hg_def]
    simp only
    rw [HeckeCharacter.coeff_one (hne q).2, one_mul, mul_assoc, ← natCast_mul_natCast_cpow,
      ← Nat.cast_mul, ← map_mul, q.2]
  rw [tsum_congr hterm, tsum_mul_right, Equiv.tsum_eq eqv (fun J ↦ (ψ J.1 : ℂ)),
    Finset.tsum_subtype (idealDivisors I) (fun J ↦ (ψ J : ℂ)), divisorSum, ofReal_sum]
end GroundTheory.Global
