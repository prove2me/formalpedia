-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.bp_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:34.955155+00:00
-- url     : https://prove2.me/submissions/fa8266e9-13e9-4bee-8cd1-4e14c37961d8

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
import Theorems.hex_63.hex_8e.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_split
import Theorems.hex_1a.hex_6d.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_alt_eq_sum
import Theorems.hex_95.hex_25.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_e_inl
import Theorems.hex_b9.hex_f3.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_e_inr
import Theorems.hex_ff.hex_ec.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_phi_inl
import Theorems.hex_88.hex_12.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_bp_phi_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {K : Type*} [Field K] {n : ℕ} (ε : Fin n → Bool) (a : Fin n → ℤ) (t : Fin n → K) :
    numK ε a t = alt (cnt ε true) (a ∘ blk ε true) (t ∘ blk ε true) *
      alt (cnt ε false) (a ∘ blk ε false) (t ∘ blk ε false) := by
  classical
  have hmem : ∀ (b : Bool) (s : Fin (cnt ε b)), ε (blk ε b s) = b := fun b s => by
    have := Finset.orderEmbOfFin_mem (univ.filter fun i : Fin n => ε i = b) rfl s
    simpa [blk] using this
  rw [bp_alt_eq_sum, bp_alt_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  unfold numK
  symm
  refine Finset.sum_bij (fun p _ => (bp_e ε).permCongr (Equiv.Perm.sumCongr p.1 p.2)) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    obtain ⟨x, rfl⟩ := (bp_e ε).surjective i
    rcases x with r | r
    · rw [bp_e_inl, bp_phi_inl, hmem, hmem]
    · rw [bp_e_inr, bp_phi_inr, hmem, hmem]
  · intro p _ q _ h
    exact Equiv.Perm.sumCongrHom_injective ((Equiv.permCongr (bp_e ε)).injective h)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmaps : Set.MapsTo ((bp_e ε).symm.permCongr σ) (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := bp_blk_surj ε true (σ (blk ε true r)) (by rw [hσ, hmem])
      refine ⟨r', ?_⟩
      rw [Equiv.permCongr_apply, Equiv.symm_symm, bp_e_inl, ← hr', ← bp_e_inl, Equiv.symm_apply_apply]
    obtain ⟨q, hq⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨q, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    have hq' : Equiv.Perm.sumCongr q.1 q.2 = (bp_e ε).symm.permCongr σ := hq
    rw [hq']
    ext i
    simp [Equiv.permCongr_apply]
  · intro p _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      bp_split ε (fun i => t (((bp_e ε).permCongr (Equiv.Perm.sumCongr p.1 p.2)) i) ^ a i)]
    simp only [bp_phi_inl, bp_phi_inr, Function.comp_apply, Units.val_mul, Int.cast_mul]
    ring
end ReciprocityTheory.ChartRestriction.TR.Weyl
