-- Prove2me | solution 1 for Formalism.L2.Col.HPar_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:53:59.178902+00:00
-- url     : https://prove2.me/submissions/72de0ea0-eb8f-4357-b1a3-b5472debc68b

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_63.hex_cc.Thm_Formalism_L2_Col_detChar_diagEmb
import Theorems.hex_3d.hex_19.Thm_Formalism_L2_Col_firstBlock_diagEmb_eq
import Theorems.hex_b6.hex_aa.Thm_Formalism_L2_Col_lamPar_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_88.hex_87.Thm_Formalism_L2_Col_HK_eq_HPar
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_39.hex_97.Thm_Formalism_L2_Col_diagEmb_mem_blockUT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) (H₀ : Subgroup (GL (Fin r) κ)) (lam₀ : ↥H₀ →* Kˣ) (χ : ℕ → κˣ →* Kˣ) :
    Lev.Split (diagEmb κ h) (⟨HPar n κ h bl H₀, lamPar h bl lam₀ χ⟩ : Lev κ K n) ⟨HK n κ r bl, lamK χ n r bl⟩
      ⟨H₀, lam₀⟩ where
  fac M hM := by
    have hM' : M ∈ HPar n κ h bl H₀ := hM
    obtain ⟨hB, h0⟩ := mem_HPar.mp hM'
    set a := blk0 n κ h bl ⟨M, hB⟩ with ha
    have hkB : (diagEmb κ h a)⁻¹ * M ∈ blockUT n κ r bl :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (diagEmb_mem_blockUT h bl a)) hB
    have hk : (diagEmb κ h a)⁻¹ * M ∈ HK n κ r bl := by
      rw [HK_eq_HPar h bl, mem_HPar]
      refine ⟨hkB, ?_⟩
      have e : (⟨(diagEmb κ h a)⁻¹ * M, hkB⟩ : ↥(blockUT n κ r bl)) =
          (⟨diagEmb κ h a, diagEmb_mem_blockUT h bl a⟩ : ↥(blockUT n κ r bl))⁻¹ * ⟨M, hB⟩ := rfl
      rw [e, map_mul, map_inv, firstBlock_diagEmb_eq, ← ha, inv_mul_cancel]
      exact Subgroup.mem_bot.mpr rfl
    refine ⟨a, h0, _, hk, (mul_inv_cancel_left _ _).symm, ?_⟩
    rw [Lev.ev_of_mem _ hM, Lev.ev_of_mem (⟨H₀, lam₀⟩ : Lev κ K r) h0,
      Lev.ev_of_mem (⟨HK n κ r bl, lamK χ n r bl⟩ : Lev κ K n) hk]
    show lamPar h bl lam₀ χ ⟨M, hM'⟩ = lam₀ ⟨a, h0⟩ * lamK χ n r bl ⟨_, hk⟩
    rw [lamPar_apply]
    congr 1
    show detChar χ n r bl ⟨M, hB⟩ = detChar χ n r bl ⟨(diagEmb κ h a)⁻¹ * M, hkB⟩
    have e : (⟨(diagEmb κ h a)⁻¹ * M, hkB⟩ : ↥(blockUT n κ r bl)) =
        (⟨diagEmb κ h a, diagEmb_mem_blockUT h bl a⟩ : ↥(blockUT n κ r bl))⁻¹ * ⟨M, hB⟩ := rfl
    rw [e, map_mul, map_inv, detChar_diagEmb, inv_one, one_mul]
  emb a ha := by
    have hm : diagEmb κ h a ∈ HPar n κ h bl H₀ :=
      mem_HPar.mpr ⟨diagEmb_mem_blockUT h bl a, by rw [firstBlock_diagEmb_eq]; exact ha⟩
    refine ⟨hm, ?_⟩
    rw [Lev.ev_of_mem (⟨HPar n κ h bl H₀, lamPar h bl lam₀ χ⟩ : Lev κ K n) hm,
      Lev.ev_of_mem (⟨H₀, lam₀⟩ : Lev κ K r) ha]
    show lamPar h bl lam₀ χ ⟨_, hm⟩ = lam₀ ⟨a, ha⟩
    rw [lamPar_apply, detChar_diagEmb, mul_one]
    congr 1
    exact Subtype.ext (firstBlock_diagEmb_eq h bl a)
  sub k hk := by
    have hk' : k ∈ HK n κ r bl := hk
    have hb : k ∈ HPar n κ h bl ⊥ := by rw [← HK_eq_HPar h bl]; exact hk'
    obtain ⟨hB, h0⟩ := mem_HPar.mp hb
    have h1 : blk0 n κ h bl ⟨k, hB⟩ = 1 := Subgroup.mem_bot.mp h0
    have hm : k ∈ HPar n κ h bl H₀ := mem_HPar.mpr ⟨hB, by rw [h1]; exact H₀.one_mem⟩
    refine ⟨hm, ?_⟩
    rw [Lev.ev_of_mem (⟨HPar n κ h bl H₀, lamPar h bl lam₀ χ⟩ : Lev κ K n) hm,
      Lev.ev_of_mem (⟨HK n κ r bl, lamK χ n r bl⟩ : Lev κ K n) hk']
    show lamPar h bl lam₀ χ ⟨_, hm⟩ = lamK χ n r bl ⟨k, hk'⟩
    rw [lamPar_apply]
    have e : (⟨blk0 n κ h bl ⟨k, HPar_le h bl H₀ hm⟩, (mem_HPar.mp hm).2⟩ : ↥H₀) = 1 := Subtype.ext h1
    rw [e, map_one, one_mul]
    rfl
end Formalism.L2.Col
