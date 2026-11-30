-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.op_BSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:46:45.32358+00:00
-- url     : https://prove2.me/submissions/9ce26adb-4a9e-45d3-b3b8-2b8d25eb3ce0

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_KZ_StabHecke_act_act
import Theorems.hex_dc.hex_71.Thm_GlobalTheory_KZ_StabHecke_polAct
import Theorems.hex_41.hex_78.Thm_GlobalTheory_KZ_StabHecke_sgD_spec
import Theorems.hex_83.hex_67.Thm_GlobalTheory_KZ_StabHecke_isCoprime_of_det
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_mul
import Theorems.hex_d8.hex_08.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_of_mem
import Theorems.hex_cc.hex_bf.Thm_GlobalTheory_KZ_StabHecke_sum_act_inv
import Theorems.hex_6c.hex_95.Thm_GlobalTheory_KZ_StabHecke_det_repT
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_KZ_StabHecke_diam_facts
import Theorems.hex_47.hex_41.Thm_GlobalTheory_KZ_StabHecke_dis_A
import Theorems.hex_d2.hex_f6.Thm_GlobalTheory_KZ_StabHecke_coset_representatives_hecke_disjoint
import Theorems.hex_c6.hex_16.Thm_GlobalTheory_KZ_StabHecke_map_T
import Theorems.hex_ab.hex_f4.Thm_GlobalTheory_KZ_StabHecke_map_U
import Theorems.hex_54.hex_14.Thm_GlobalTheory_KZ_StabHecke_heckeT_eq
import Theorems.hex_f0.hex_61.Thm_GlobalTheory_KZ_StabHecke_heckeU_eq
import Theorems.hex_6c.hex_af.Thm_GlobalTheory_KZ_StabHecke_Pol_sum
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable {l : ℕ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution (X : Tower Ω ε) [Fact l.Prime]
    (hA : ∀ (g : GQ), ∀ a ∈ X.A l, X.kmap l (X.sl g).toRingEquiv a ∈ X.A l) (N w : ℕ)
    (hN : 0 < N) (hNl : Nat.Coprime N l) (T : Letter) (hT : admitted N l T) (b : X.Fn l) (hb : b ∈ X.BSet N l w) :
    X.op N l T b ∈ X.BSet N l w := by
  have hl : l.Prime := Fact.out
  cases T with
  | T q =>
    obtain ⟨hq, hqd⟩ := hT
    have hqN : Nat.Coprime q N := (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun h => hqd (dvd_mul_of_dvd_left h l))
    have hql' : Nat.Coprime q l := (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun h => hqd (Dvd.dvd.mul_left h N))
    have hql : IsCoprime (q : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.mpr hql'
    have hσ := sgD_spec N l q hl hN hNl hqN
    show X.heckeT N l q b ∈ X.BSet N l w
    refine ⟨?_, ?_⟩
    · rw [heckeT_eq]; exact Pol_sum X l w _ _ (fun o _ => polAct X l w _ (hA _) b hb.1)
    · intro γ hγ
      rw [heckeT_eq]
      exact sum_act_inv X l N (repT q (sgD N l q)) (fun o => by rw [det_repT]; exact_mod_cast hq.pos) γ
        (map_T hq hσ hql γ hγ) (coset_representatives_hecke_disjoint hq _) b hb.2
  | U =>
    show X.heckeU l b ∈ X.BSet N l w
    refine ⟨?_, ?_⟩
    · rw [heckeU_eq]; exact Pol_sum X l w _ _ (fun j _ => polAct X l w _ (hA _) b hb.1)
    · intro γ hγ
      rw [heckeU_eq]
      exact sum_act_inv X l N (repU l) (fun j => by simp [repU, Matrix.det_fin_two]; exact hl.pos) γ
        (map_U hl γ hγ) (fun j j' h H => Fin.ext (dis_A j j' j.2 j'.2 _ H)) b hb.2
  | D d =>
    have hσ := sgD_spec N l d hl hN hNl hT
    show X.act l (sgD N l d : Matrix (Fin 2) (Fin 2) ℤ) b ∈ X.BSet N l w
    refine ⟨polAct X l w _ (hA _) b hb.1, ?_⟩
    intro γ hγ
    obtain ⟨h1, h2, h3, h4⟩ := diam_facts hσ
    have hPγ := congruenceCondition_of_mem hγ
    have hdet1 : ∀ h : SL(2, ℤ), 0 < (h : Matrix (Fin 2) (Fin 2) ℤ).det := fun h => by
      rw [Matrix.SpecialLinearGroup.det_coe]; exact one_pos
    set σ := sgD N l d with hσdef
    have hgσ : ((σ * γ * σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (σ : Matrix (Fin 2) (Fin 2) ℤ) =
        (σ : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
    have e00 : ((σ : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = σ 0 0 * γ 0 0 + σ 0 1 * γ 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : ((σ : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = σ 1 0 * γ 0 0 + σ 1 1 * γ 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hg : σ * γ * σ⁻¹ ∈ Gam N l := by
      refine mem_Gam_of_mul N l _ _ _ hgσ h1 h2 (isCoprime_of_det h4 h1) (isCoprime_of_det h4 h2) ?_ ?_ ?_
      · rw [e00, show σ 0 0 * γ 0 0 + σ 0 1 * γ 1 0 - σ 0 0 = σ 0 0 * (γ 0 0 - 1) + σ 0 1 * γ 1 0 by ring]
        exact dvd_add (dvd_mul_of_dvd_right hPγ.1 _) (dvd_mul_of_dvd_right hPγ.2.1 _)
      · rw [e10]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right hPγ.2.1 _)
      · rw [e10]; exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right hPγ.2.2.1 _)
    calc X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) (X.act l (σ : Matrix (Fin 2) (Fin 2) ℤ) b)
        = X.act l ((σ : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ)) b := act_act X l _ _ (hdet1 γ) (hdet1 σ) b
      _ = X.act l (((σ * γ * σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (σ : Matrix (Fin 2) (Fin 2) ℤ)) b := by rw [hgσ]
      _ = X.act l (σ : Matrix (Fin 2) (Fin 2) ℤ) (X.act l ((σ * γ * σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) b) :=
          (act_act X l _ _ (hdet1 σ) (hdet1 _) b).symm
      _ = X.act l (σ : Matrix (Fin 2) (Fin 2) ℤ) b := by rw [hb.2 _ hg]
end GlobalTheory.KZ.StabHecke
