-- Prove2me | solution 1 for GlobalTheory.BranchNormBound.brStd_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:11:46.035712+00:00
-- url     : https://prove2.me/submissions/584ac9fc-849c-4ce6-b2c5-41c01ae6827e

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_ef.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingMapHermitianNormLeProdBounds
import Theorems.hex_a2.hex_03.Thm_Formalism_L2_DIV_pairingBExtremal_holds
import Theorems.hex_65.hex_40.Thm_GlobalTheory_BranchNorm_IsBlock_posDef
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_BranchNorm_adjoint
import Theorems.hex_be.hex_67.Thm_GlobalTheory_BranchNorm_br_tr
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_BranchNorm_cBr_ne
import Theorems.hex_16.hex_01.Thm_GlobalTheory_BranchNorm_exists_GL
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_BranchNorm_kapBr_map
import Theorems.hex_b8.hex_c0.Thm_GlobalTheory_BranchNorm_kapBr_pos
import Theorems.hex_23.hex_0e.Thm_GlobalTheory_BranchNorm_norm_le
import Theorems.hex_6d.hex_61.Thm_GlobalTheory_BranchNorm_pairK_pos
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_BranchNorm_pairK_star
import Theorems.hex_1a.hex_27.Thm_GlobalTheory_BranchNormBound_const_le
import Theorems.hex_77.hex_41.Thm_GlobalTheory_BranchNormBound_sumGram_one
import Theorems.hex_4f.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_sumGram_entries
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms GlobalTheory.BranchFormula
theorem brNorm : BrNorm := by
  intro K _ _ s hs ι _ N n hN lam sg hI hS G' hG' g t T hT ht
  subst hN
  have : CharZero K := (RingHom.charZero_iff s.injective).2 inferInstance
  have ht0 : ∀ τ, 0 < ‖s (t τ)‖ ^ 2 := fun τ => by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => hT.ne' ?_
    have := ht τ
    rw [← h] at this
    exact_mod_cast (by simpa using this.symm : (T : ℂ) = 0)
  have hg : ∀ τ, s (g τ) = ((T / ‖s (t τ)‖ ^ 2 : ℝ) : ℂ) := fun τ => by
    rw [Complex.ofReal_div, ← ht τ, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ht0 τ).ne')]
  have hg0 : ∀ τ, 0 < s (g τ) := fun τ => by rw [hg]; exact Complex.zero_lt_real.2 (div_pos hT (ht0 τ))
  have hb : ∀ τ, IsBlock rfl (sumGram (n + 1) (G' τ) (g τ)) (G' τ) (g τ) := fun τ => sumGram_entries rfl _ _
  have hG : ∀ τ, ((sumGram (n + 1) (G' τ) (g τ)).map s).PosDef := fun τ =>
    IsBlock.posDef (A := (G' τ).map s) (t := s (g τ)) ⟨fun a b => congrArg s ((hb τ).1 a b),
      fun a => ⟨(congrArg s ((hb τ).2.1 a).1).trans (map_zero s), (congrArg s ((hb τ).2.1 a).2).trans (map_zero s)⟩,
      congrArg s (hb τ).2.2⟩ (hG' τ) (hg0 τ)
  choose u' hu' using fun τ => exists_GL s (hG' τ)
  choose u hu using fun τ => exists_GL s (hG τ)
  have hA := adjoint hI hS u' u g t (fun τ h => (hg0 τ).ne' (by rw [h, map_zero])) fun τ => by rw [hu, hu']; exact hb τ
  simp only [hu, hu'] at hA
  set A := star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) • tr K lam sg with hAdef
  set k : K := (∏ τ, t τ ^ (-nBr (lam τ) (sg τ))) * star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) *
    ((∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) * brConst rfl K lam sg) with hkdef
  have hPA : ∀ y, brAt rfl lam sg t (A y) = k • y := fun y => by
    rw [brAt, hAdef, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, br_tr hI hS, smul_smul, smul_smul]
  have hk : s k = (brSq rfl lam sg T : ℝ) := by
    simp only [hkdef, brSq, brConst, map_mul, map_prod, hs, star_prod, map_zpow₀, star_zpow₀, map_intCast, kapBr_map,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have e1 : ((kapBr ℝ rfl (lam τ) (sg τ) : ℝ) : ℂ) = kapBr ℂ rfl (lam τ) (sg τ) := kapBr_map Complex.ofRealHom
    have e2 : s (t τ) * star (s (t τ) * s (g τ)) = (T : ℂ) := by
      rw [star_mul', (IsSelfAdjoint.of_nonneg (hg0 τ).le).star_eq, ← mul_assoc, ← ht τ, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_zpow, e2]
    push_cast
    rw [e1]
    ring
  have hκ : 0 < brSq rfl lam sg T := Finset.prod_pos fun τ _ => mul_pos (zpow_pos hT _)
    (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.2 (cBr_ne (hI τ)))) (kapBr_pos (hI τ) (hS τ)))
  have hAA : ∀ y y', s (pairK lam (fun τ => sumGram (n + 1) (G' τ) (g τ)) (A y) (A y')) =
      (brSq rfl lam sg T : ℝ) * s (pairK sg G' y y') := fun y y' => by
    rw [hA, hPA, map_smul, smul_eq_mul, map_mul, hk]
  refine ⟨hκ, ⟨A, hA, hAA⟩, fun f => norm_le s hs _ _ (pairK_star s hs lam hG) (pairK_star s hs sg hG')
    (pairK_pos s hs lam hG) _ A hA hk hκ hPA f, A (hiV K sg), fun h0 => ?_, ?_⟩
  · have h1 := hPA (hiV K sg)
    rw [h0, map_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · rw [h, map_zero] at hk
      exact hκ.ne (by exact_mod_cast hk)
    · have h2 := pairingBExtremal_holds K ι n sg 1
      have h3 : extVV K sg = 0 := congrArg Subtype.val h
      rw [extVV, ten] at h3
      rw [ten, h3] at h2
      simp at h2
  · rw [nrmSq, nrmSq, hAA, hPA, map_smul, (pairK sg G').map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul s k, hk, map_mul s, starRingEnd_apply, hs, hk]
    simp
end GlobalTheory.BranchNorm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.BranchNormBound
open GlobalTheory.BranchFormula GlobalTheory.BranchNorm GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
theorem solution {ι : Type} [Fintype ι] {n N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N) (σ : ι → DomWeight n)
    (hI : ∀ τ, Interlace hN (Λ τ) (σ τ)) (hS : ∀ τ, SameShift (Λ τ) (σ τ)) (x : VV ℂ Λ) :
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (brStd hN Λ σ x) (brStd hN Λ σ x)).re ≤
      (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm (Λ τ) (σ τ) ^ 2) *
        (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) x x).re := by
  subst hN
  have h1 : ∀ m : ℕ, ((1 : Matrix (Fin m) (Fin m) ℂ).map (RingHom.id ℂ)).PosDef := fun m => by
    simpa using (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef)
  have h := (brNorm ℂ (RingHom.id ℂ) (fun _ => rfl) ι (n + 1) n rfl Λ σ hI hS (fun _ => 1) (fun _ => h1 n)
    (fun _ => 1) (fun _ => 1) 1 one_pos (fun _ => by simp)).2.2.1 x
  simp only [nrmSq, sumGram_one, brAt, one_zpow, Finset.prod_const_one, one_smul, RingHom.id_apply, brSq, one_mul] at h
  have hp := pairK_pos (RingHom.id ℂ) (fun _ => rfl) Λ (G := fun _ => 1) (fun _ => h1 _) x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
  exact Finset.prod_le_prod (fun τ _ => mul_nonneg (sq_nonneg _) (kapBr_pos (hI τ) (hS τ)).le)
    fun τ _ => const_le (hI τ) (hS τ)
