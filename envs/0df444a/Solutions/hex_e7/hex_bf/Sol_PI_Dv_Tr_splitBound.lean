-- Prove2me | solution 1 for PI.Dv.Tr.splitBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:06.316934+00:00
-- url     : https://prove2.me/submissions/b5679cde-0257-4d54-8b7d-d19a4e7c130e

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_b4.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegGeOfInj
import Definitions.hex_85.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_FgOfLeL
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_e6.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFiniteOrder
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Theorems.hex_c6.hex_f4.Thm_PI_Dv_Tr_card_S_le
import Theorems.hex_14.hex_38.Thm_PI_Dv_Tr_dim_sq_le
import Theorems.hex_13.hex_08.Thm_PI_Dv_Tr_finrank_range_eps_mul_eS_eq_nS_mul
import Theorems.hex_cc.hex_60.Thm_PI_Dv_Tr_ge_mem
import Theorems.hex_78.hex_cd.Thm_PI_Dv_Tr_ge_norm
import Theorems.hex_50.hex_2d.Thm_PI_Dv_Tr_eG_eps_eS
import Theorems.hex_fd.hex_10.Thm_PI_Dv_Tr_eS_eps_eS
import Theorems.hex_a6.hex_f2.Thm_PI_Dv_Tr_eS_eps_eG
import Theorems.hex_49.hex_c1.Thm_PI_Dv_Tr_eG_eps_eG
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_bf.Thm_Formalism_HN_piSum
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_0c.hex_88.Thm_PI_Dv_Tr_degL_eq
import Theorems.hex_aa.hex_84.Thm_PI_Dv_Tr_deg_ge_of_inj
import Theorems.hex_fa.hex_4b.Thm_PI_Dv_Tr_fg_of_le_L
import Theorems.hex_69.hex_86.Thm_PI_Dv_Tr_rankPart
import Theorems.hex_7d.hex_c8.Thm_PI_Dv_Tr_realize_le
import Theorems.hex_5f.hex_27.Thm_PI_Dv_Tr_rkL_cut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv Module NumberField
namespace PI.Dv.Tr
theorem _root_.solution : SplitBound := by
  intro K _ _ _ _ G _ _ T P0 P hM A ρ hA
  classical
  have hfd : FiniteDimensional K A.V := Module.Finite.of_basis A.b
  set ρR := Formalism.HermitianLatticesTheory.realize A.b A.X with hρR
  set L1 := cut A ρ (eps P * eG T) A.L with hL1def
  set L1s : T.S → Submodule (𝓞 K) A.V := fun s => cut A ρ (eps P * eS T s) A.L with hL1sdef
  set Pi : Submodule (𝓞 K) (T.S → A.V) := Submodule.pi Set.univ L1s with hPidef
  set ρP := Formalism.HN.piReal (fun _ : T.S => ρR) with hρP
  set dK : ℝ := (finrank ℚ K : ℝ) with hdK
  set R : ℕ := rkT T P0 P A ρ with hRdef
  have hdK0 : 0 < dK := by rw [hdK]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hL1 : L1 ≤ A.L := inf_le_left
  have hL1s : ∀ s, L1s s ≤ A.L := fun s => inf_le_left
  have lat : ∀ N : Submodule (𝓞 K) A.V, N ≤ A.L → Formalism.HN.IsLat ρR N :=
    fun N hN => (Formalism.HN.plLat K A.V A.ι A.b A.X hA.1.1 N (fg_of_le_L A hA.1 N hN)).1
  have hrkZ : ∀ N : Submodule (𝓞 K) A.V, N ≤ A.L → (Formalism.HN.rk ρR N : ℝ) = dK * (Formalism.HN.rkK N : ℝ) := by
    intro N hN
    rw [(Formalism.HN.plLat K A.V A.ι A.b A.X hA.1.1 N (fg_of_le_L A hA.1 N hN)).2.1]
    push_cast
    rfl
  obtain ⟨hPiLat, hPirk, hPideg, -⟩ := Formalism.HN.piSum (𝓞 K) T.S (fun _ => A.V) (fun _ => _)
    (fun _ => ρR) L1s (fun s => lat _ (hL1s s))
  have hrkK1 : Formalism.HN.rkK L1 = R := rankPart K G T P0 P hM A ρ hA
  have hrkKs : ∀ s, Formalism.HN.rkK (L1s s) = nS T P s * rS T P0 A ρ s := by
    intro s
    show rkL A (cut A ρ (eps P * eS T s) A.L) = _
    rw [rkL_cut A hA.1, finrank_range_eps_mul_eS_eq_nS_mul T P0 P hM ρ s, rS, rkL_cut A hA.1]
  have hRsum : ((R : ℕ) : ℝ) = ∑ s, ((Formalism.HN.rkK (L1s s) : ℕ) : ℝ) := by
    rw [hRdef, rkT]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hrkKs s]
    push_cast
    rfl
  have hrkPi : (Formalism.HN.rk ρP Pi : ℝ) = dK * R := by
    rw [hρP, hPidef, hPirk]
    push_cast
    rw [hRsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hrkZ _ (hL1s s)
  have hrk1 : (Formalism.HN.rk ρR L1 : ℝ) = dK * R := by rw [hrkZ L1 hL1, hrkK1]

  have hnormP : ∀ x : T.S → A.V, ‖ρP x‖ ^ 2 = ∑ s, ‖ρR (x s)‖ ^ 2 := by
    intro x
    rw [hρP, PiLp.norm_sq_eq_of_L2]
    rfl
  have hcardS : (Fintype.card T.S : ℝ) ≤ Fintype.card G := by exact_mod_cast card_S_le T
  have hG1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by linarith
  have hmemPi : ∀ x : T.S → A.V, x ∈ Pi ↔ ∀ s, x s ∈ L1s s := by
    intro x
    simp [hPidef, Submodule.mem_pi]

  let fA : (T.S → A.V) →+ A.V :=
    { toFun := fun x => ∑ s, x s
      map_zero' := by simp
      map_add' := by intro x y; simp [Finset.sum_add_distrib] }
  have hfA : ∀ x, fA x = ∑ s, x s := fun x => rfl
  have hA1 : ∀ x ∈ Pi, fA x ∈ L1 := by
    intro x hx
    rw [hmemPi] at hx
    rw [hfA]
    refine Submodule.mem_inf.mpr ⟨A.L.sum_mem fun s _ => (Submodule.mem_inf.mp (hx s)).1, ?_⟩
    show ∑ s, x s ∈ LinearMap.range (ρ.asAlgebraHom (eps P * eG T))
    refine Submodule.sum_mem _ fun s _ => ?_
    obtain ⟨z, hz⟩ := (Submodule.mem_inf.mp (hx s)).2
    refine ⟨ρ.asAlgebraHom (eps P * eS T s) z, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, eG_eps_eS, hz]
  have hA2 : ∀ x ∈ Pi, fA x = 0 → x = 0 := by
    intro x hx h0
    rw [hmemPi] at hx
    funext t
    have hproj : ∀ s, ρ.asAlgebraHom (eS T t) (x s) = if s = t then x s else 0 := by
      intro s
      obtain ⟨z, hz⟩ := (Submodule.mem_inf.mp (hx s)).2
      rw [← hz, ← Module.End.mul_apply, ← map_mul, eS_eps_eS]
      split_ifs <;> simp
    have := congrArg (ρ.asAlgebraHom (eS T t)) h0
    rw [hfA, map_sum, map_zero] at this
    simp only [hproj, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  have hA3 : ∀ x ∈ Pi, ‖ρR (fA x)‖ ≤ Real.sqrt (Fintype.card G) * ‖ρP x‖ := by
    intro x _
    rw [hfA, map_sum]
    have h1 : ‖∑ s, ρR (x s)‖ ≤ ∑ s, ‖ρR (x s)‖ := norm_sum_le _ _
    have h2 : (∑ s, ‖ρR (x s)‖) ^ 2 ≤ (Fintype.card T.S : ℝ) * ∑ s, ‖ρR (x s)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ‖∑ s, ρR (x s)‖ ^ 2 ≤ (Real.sqrt (Fintype.card G) * ‖ρP x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hGpos.le, hnormP]
      calc ‖∑ s, ρR (x s)‖ ^ 2 ≤ (∑ s, ‖ρR (x s)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (Fintype.card T.S : ℝ) * ∑ s, ‖ρR (x s)‖ ^ 2 := h2
        _ ≤ (Fintype.card G : ℝ) * ∑ s, ‖ρR (x s)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcardS (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  have degA := deg_ge_of_inj ρP ρR Pi L1 hPiLat (lat L1 hL1) fA hA1 hA2
    (by exact_mod_cast hrkPi.trans hrk1.symm) (Real.sqrt (Fintype.card G)) (Real.sqrt_pos.mpr hGpos) hA3

  let fB : A.V →+ (T.S → A.V) :=
    { toFun := fun x s => ρ.asAlgebraHom (((Fintype.card G : ℕ) : K) • eS T s) x
      map_zero' := by funext s; simp
      map_add' := by intro x y; funext s; simp }
  have hfB : ∀ x s, fB x s = ρ.asAlgebraHom (((Fintype.card G : ℕ) : K) • eS T s) x := fun x s => rfl
  have hB1 : ∀ x ∈ L1, fB x ∈ Pi := by
    intro x hx
    rw [hmemPi]
    intro s
    rw [hfB]
    refine Submodule.mem_inf.mpr ⟨ge_mem T A ρ hA s x (Submodule.mem_inf.mp hx).1, ?_⟩
    obtain ⟨z, hz⟩ := (Submodule.mem_inf.mp hx).2
    show _ ∈ LinearMap.range (ρ.asAlgebraHom (eps P * eS T s))
    refine ⟨ρ.asAlgebraHom (((Fintype.card G : ℕ) : K) • eG T) z, ?_⟩
    rw [← hz, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, eS_eps_eG]
  have hB2 : ∀ x ∈ L1, fB x = 0 → x = 0 := by
    intro x hx h0
    obtain ⟨z, hz⟩ := (Submodule.mem_inf.mp hx).2
    have hG0 : ((Fintype.card G : ℕ) : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hes : ∀ s, ρ.asAlgebraHom (eS T s) x = 0 := by
      intro s
      have := congrFun h0 s
      rw [hfB, map_smul, LinearMap.smul_apply] at this
      exact (smul_eq_zero.mp this).resolve_left hG0
    have hx' : ρ.asAlgebraHom (eG T) x = x := by
      rw [← hz, ← Module.End.mul_apply, ← map_mul, eG_eps_eG]
    rw [← hx', eG, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun s _ => hes s
  have hB3 : ∀ x ∈ L1, ‖ρP (fB x)‖ ≤ Real.sqrt ((Fintype.card G : ℝ) ^ 5) * ‖ρR x‖ := by
    intro x _
    have hs : ∀ s, ‖ρR (fB x s)‖ ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) * ‖ρR x‖ := by
      intro s
      have hds : ((finrank K (T.W s) : ℝ) * (finrank K (T.W s) : ℝ)) ≤ Fintype.card G := by
        exact_mod_cast dim_sq_le T s
      have h1 := realize_le A.b A.X (fun y => fB y s) ((Fintype.card G : ℝ) *
        ((finrank K (T.W s) : ℝ) * (finrank K (T.W s) : ℝ))) (by positivity)
        (fun v y => ge_norm T A ρ hA s v y) x
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left hds hGpos.le
    have h3 : ‖ρP (fB x)‖ ^ 2 ≤ (Real.sqrt ((Fintype.card G : ℝ) ^ 5) * ‖ρR x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnormP]
      calc ∑ s, ‖ρR (fB x s)‖ ^ 2 ≤ ∑ s : T.S, ((Fintype.card G : ℝ) * (Fintype.card G : ℝ) * ‖ρR x‖) ^ 2 :=
            Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hs s) 2
        _ = (Fintype.card T.S : ℝ) * ((Fintype.card G : ℝ) ^ 4 * ‖ρR x‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) ^ 4 * ‖ρR x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = (Fintype.card G : ℝ) ^ 5 * ‖ρR x‖ ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
  have degB := deg_ge_of_inj ρR ρP L1 Pi (lat L1 hL1) hPiLat fB hB1 hB2
    (by exact_mod_cast hrk1.trans hrkPi.symm) (Real.sqrt ((Fintype.card G : ℝ) ^ 5)) (by positivity) hB3

  have hconv1 := degL_eq A hA.1 L1 hL1
  have hconvs : ∑ s, degL A (L1s s) = (2 / dK) * Formalism.HN.deg ρP Pi + (R : ℝ) * kap K := by
    rw [hρP, hPidef, hPideg, hRsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => degL_eq A hA.1 (L1s s) (hL1s s)
  have hlogA : Real.log (Real.sqrt (Fintype.card G)) = laG G / 2 := by
    rw [Real.log_sqrt hGpos.le]; rfl
  have hlogB : Real.log (Real.sqrt ((Fintype.card G : ℝ) ^ 5)) = 5 * laG G / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_pow]; unfold laG; push_cast; ring
  have hla : 0 ≤ laG G := Real.log_nonneg hG1
  rw [hlogA, hrkPi] at degA
  rw [hlogB, hrk1] at degB
  show |degL A L1 - ∑ s, degL A (L1s s)| ≤ 5 * laG G * (R : ℝ)
  rw [hconvs, hconv1, hrkK1]
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hexpr : (2 / dK * Formalism.HN.deg ρR L1 + (R : ℝ) * kap K) - (2 / dK * Formalism.HN.deg ρP Pi + (R : ℝ) * kap K) =
      (2 / dK) * (Formalism.HN.deg ρR L1 - Formalism.HN.deg ρP Pi) := by ring
  have hD1 : -(dK * R * (laG G / 2)) ≤ Formalism.HN.deg ρR L1 - Formalism.HN.deg ρP Pi := by linarith
  have hD2 : Formalism.HN.deg ρR L1 - Formalism.HN.deg ρP Pi ≤ dK * R * (5 * laG G / 2) := by linarith
  have hc : 0 < 2 / dK := by positivity
  have e1 : (2 / dK) * (dK * R * (laG G / 2)) = R * laG G := by field_simp
  have e2 : (2 / dK) * (dK * R * (5 * laG G / 2)) = 5 * R * laG G := by field_simp
  have m1 := mul_le_mul_of_nonneg_left hD1 hc.le
  have m2 := mul_le_mul_of_nonneg_left hD2 hc.le
  rw [mul_neg, e1] at m1
  rw [e2] at m2
  have hRla : 0 ≤ R * laG G := mul_nonneg hR0 hla
  rw [hexpr, abs_le]
  constructor <;> linarith
end PI.Dv.Tr
