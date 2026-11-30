-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.bootstrap_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:28.708179+00:00
-- url     : https://prove2.me/submissions/805cf379-7992-471e-b283-124992e926b3

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Definitions.hex_cb.hex_37.Def_KCF_BSD_6

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

set_option maxHeartbeats 8000000 in
theorem inst_ok (k Δ₁ r D0 L1 bb R0 n0 Dg Q1 d C' cp Dl m0 c0 : ℕ) (β₀ CS cS C1 q0 : ℝ) (PS PL PT : Program)
    (pS qS pL qL pT qT : Polynomial ℕ) (I : ListInstance) (hI : MaxListLE k I)
    (hk : 3 ≤ k) (hβ₀ : 0 < β₀) (hr1 : 1 ≤ r) (hbb1 : 1 ≤ bb) (hbb : bb ≤ 2 ^ (r - 1))
    (hqbb : 1 ≤ q0 * bb) (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1 / 4)
    (hq0d : q0 = (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (min β₀ 1 / 8) / 8)
    (hR0 : 4 / min β₀ 1 ≤ (R0 : ℝ)) (hR01 : 1 ≤ R0)
    (hC1 : 1 ≤ C1) (hC2 : C1 < 2) (hDl : Dl = r * (1 + 4 * (k * Δ₁)))
    (hdec : RandDecidesBy PL pL qL encList ListInstance.n
      (fun J => MaxListLE k J ∧ IsBoundedGraph (1 / (R0 : ℝ)) (Dl : ℝ) J.G) ListColorable
      (fun J => C1 ^ J.n) (expErr 1) zeroErr)
    (hD0 : 4 * (r + 1) / min β₀ 1 ≤ (D0 : ℝ)) (hD0r : r + 1 ≤ D0)
    (hL1 : (r : ℝ) / (2 * q0) ≤ (L1 : ℝ)) (hL1r : r ≤ L1)
    (hA : (2 : ℝ) ^ (r - 1) * CS ^ (D0 * L1) ≤ 2 ^ (D0 * L1 - 1))
    (hB : (2 : ℝ) ^ r * (k : ℝ) ^ (r + 1) * C1 ^ D0 ≤ ((C1 + 2) / 2) ^ D0)
    (hσ : (1 : ℝ) / (D0 * L1 : ℕ) ≤ (2 - C1) / 2)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (hcS : 0 < cS)
    (hn0 : n0 = D0 * L1 + ⌈1 / cS⌉₊ + 1)
    (hseed : AllRunsBounded PS qS (encList I) (budget pS (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤ coinFrac PS (encList I) (budget pS (encList I) (CS ^ I.n)) (IsColoringOutput I))
    (hTB : RandDecidesBy PT pT qT encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TTf
      (expErr 1) zeroErr)
    (hQS : qS.eval 1 ≤ Q1) (hQL : qL.eval 1 ≤ Q1) (hQT : qT.eval 1 ≤ Q1)
    (hDS : qS.natDegree ≤ Dg) (hDL : qL.natDegree ≤ Dg) (hDT : qT.natDegree ≤ Dg)
    (hd : d = 2 * Dg + 1) (hC' : C' = Q1 * 4 ^ Dg + 2) (hcp : cp = CPof PS + CPof PL + CPof PT)
    (hm0 : m0 = 3 * (PS.length + PL.length + PT.length) + d + Dl + k + r + n0 + 4296)
    (hc0 : c0 = cp + n0 + r + D0 + L1 + bb + R0 + Dl + k + 1000) :
    AllRunsBounded ((mainP (MAIN d C' cp D0 L1 r bb n0 k Dl R0 PS PL PT).code).compile 0) (qB C' d bb k c0)
        (encList I) (budget (pB C' d m0 (bb * 2 ^ (D0 * L1)) n0 pS pL pT) (encList I)
          ((2 - 1 / ((D0 * L1 : ℕ) : ℝ)) ^ I.n)) ∧
    (ListColorable I → 1 - expErr 1 I.n ≤
      coinFrac ((mainP (MAIN d C' cp D0 L1 r bb n0 k Dl R0 PS PL PT).code).compile 0) (encList I)
        (budget (pB C' d m0 (bb * 2 ^ (D0 * L1)) n0 pS pL pT) (encList I)
          ((2 - 1 / ((D0 * L1 : ℕ) : ℝ)) ^ I.n)) (· = [1])) ∧
    (¬ ListColorable I → 1 - zeroErr I.n ≤
      coinFrac ((mainP (MAIN d C' cp D0 L1 r bb n0 k Dl R0 PS PL PT).code).compile 0) (encList I)
        (budget (pB C' d m0 (bb * 2 ^ (D0 * L1)) n0 pS pL pT) (encList I)
          ((2 - 1 / ((D0 * L1 : ℕ) : ℝ)) ^ I.n)) (· = [0])) := by

  obtain ⟨bs, hbs⟩ : ∃ x, x = bitSize (encList I) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x, x = (encList I).length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = I.n := ⟨_, rfl⟩
  have hLb : L ≤ bs := by rw [hL, hbs]; exact length_le_bitSize _
  have hnL : n < L := by rw [hn, hL]; exact n_lt_zL I
  have hzL : zL I = L := by rw [hL]; rfl
  have hNE := NE_le_zL I
  have hDCn := DC_le_NE I
  obtain ⟨m, hm⟩ : ∃ x, x = n / D0 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ x, x = m / L1 := ⟨_, rfl⟩
  have hD01 : 1 ≤ D0 := by omega
  have hL11 : 1 ≤ L1 := by omega
  have hℓm : ℓ ≤ m := by rw [hℓ]; exact Nat.div_le_self _ _
  have hmn : m ≤ n := by rw [hm]; exact Nat.div_le_self _ _
  have hmD : m * D0 ≤ n := by rw [hm]; exact Nat.div_mul_le_self _ _
  have hℓL : ℓ * L1 ≤ m := by rw [hℓ]; exact Nat.div_mul_le_self _ _
  have hℓn : I.n / D0 / L1 = ℓ := by rw [hℓ, hm, hn]
  have hmn' : I.n / D0 = m := by rw [hm, hn]
  obtain ⟨M', hM'⟩ : ∃ x, x = m * (r + 1) := ⟨_, rfl⟩
  have hM'n : M' ≤ n := by rw [hM']; exact le_trans (Nat.mul_le_mul_left _ hD0r) hmD
  obtain ⟨T, hT⟩ : ∃ x, x = D0 * L1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hrT : r ≤ T := by rw [hT]; exact le_trans hL1r (Nat.le_mul_of_pos_left _ (by omega))
  have hD0T : D0 ≤ T := by rw [hT]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨E, hE⟩ : ∃ x, x = C' * (bs + 1) ^ d := ⟨_, rfl⟩
  obtain ⟨Qb, hQb⟩ : ∃ x, x = 2 * bs + (bs + 1) * (bs + 2) := ⟨_, rfl⟩
  have eS := E_ok qS Q1 Dg bs Qb hQS hDS (by rw [hQb])
  have eL := E_ok qL Q1 Dg bs Qb hQL hDL (by rw [hQb])
  have eT := E_ok qT Q1 Dg bs Qb hQT hDT (by rw [hQb])
  rw [← hC', ← hd, ← hE] at eS eL eT
  have hbQ : bs ≤ Qb := by rw [hQb]; omega
  have hqSb : qS.eval bs ≤ qS.eval Qb := peval_mono qS hbQ
  have hqL2 : qL.eval (2 * bs) ≤ qL.eval Qb := peval_mono qL (by rw [hQb]; omega)
  have hE2 : 2 ^ E = 2 * 2 ^ (E - 1) := by rw [← pow_succ']; congr 1; omega
  have hEL : L ≤ 2 ^ (E - 1) := le_trans (by omega) (Nat.lt_two_pow_self (n := E - 1)).le
  obtain ⟨S0, hS0⟩ : ∃ x, x = L + c0 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ x, x = E + ((bs + 8) * 36028797018963968 + bs + (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0)) := ⟨_, rfl⟩
  obtain ⟨Z, hZW, hZS, hZrn, hZR0, hZkA, hZN, hZU, hZST, hZTS⟩ := rooms E L cp S0 r k R0 bb n ℓ M' W bs hnL.le
    (le_trans hℓm hmn) hM'n (by omega) hbb1 (by omega) (by omega)
  obtain ⟨STEP, hSTEP⟩ : ∃ x, x = STEPv I d C' cp := ⟨_, rfl⟩
  have hSTEPe : STEP = 2 ^ E + L + cp + 1 := by rw [hSTEP, hE, hbs, hL]; rfl
  rw [← hSTEPe] at hZST hZTS
  obtain ⟨A, hAd⟩ : ∃ x, x = k ^ M' := ⟨_, rfl⟩
  rw [← hAd] at hZkA hZTS
  obtain ⟨N, hN⟩ : ∃ x, x = (n + 1) * bb ^ (ℓ + 1) := ⟨_, rfl⟩
  rw [← hN] at hZN hZTS
  have hNtr : NTr I D0 L1 bb = N := by rw [hN, ← hℓn, hn]; rfl
  obtain ⟨TS, hTS⟩ : ∃ x, x = STEP + A * STEP + STEP := ⟨_, rfl⟩
  rw [← hTS] at hZTS
  have hzN0 : zN0 I = 33 * L + 560 := by rw [zN0_eq, hzL]

  obtain ⟨BS, hBS⟩ : ∃ x, x = budget pS (encList I) (CS ^ I.n) := ⟨_, rfl⟩
  obtain ⟨Bx, hBx⟩ : ∃ x, x = ⌈((pL.eval (2 * bitSize (encList I)) : ℕ) : ℝ) * C1 ^ I.n⌉₊ := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ x, x = ⌈((pT.eval (2 * bitSize (encList I) + (bitSize (encList I) + 1) * (bitSize (encList I) + 2)) : ℕ) : ℝ) * (2 * 2 ^ (I.n - r * ℓ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ x, x = if I.n < n0 then BSm I pT TTf else 0 := ⟨_, rfl⟩
  obtain ⟨KT, hKT⟩ : ∃ x, x = KTRIAL I k r m ℓ BS Bx Bt := ⟨_, rfl⟩
  obtain ⟨TT1, hTT1⟩ : ∃ x, x = CTRIAL I k Dl R0 r m ℓ PS PL PT BS Bx Bt := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ x : ℝ, x = if ListColorable I then q0 ^ (ℓ + 1) else 0 := ⟨_, rfl⟩
  rw [← hBS] at hseed
  have hqℓ1 : q0 ^ (ℓ + 1) ≤ 1 := pow_le_one₀ hq00 (by linarith)
  have hqq0 : 0 ≤ qq := by rw [hqq]; split_ifs <;> positivity
  have hqq1 : qq ≤ 1 := by rw [hqq]; split_ifs <;> linarith
  have hβ : 0 < min β₀ 1 := lt_min hβ₀ one_pos
  have hq0p : 0 < q0 := by rw [hq0d]; positivity
  have hcpS : CPof PS ≤ cp := by omega
  have hcpL : CPof PL ≤ cp := by omega
  have hcpT : CPof PT ≤ cp := by omega
  have hmMp : m * (r + 1) = M' := hM'.symm
  have hAk : k ^ (m * (r + 1)) = A := by rw [hAd, hM']
  have hW64 : (bs + 8) * 36028797018963968 + bs + n + 3 ≤ W := by omega

  have hTR' := inst_TR k Δ₁ r D0 L1 bb R0 n0 Dg Q1 d C' cp Dl m0 c0 β₀ CS cS C1 q0 PS PL PT pS qS pL qL pT qT I hI hk hβ₀ hr1 hbb1 hbb hqbb hq00 hq01 hq0d hR0 hR01 hC1 hC2 hDl hdec hD0 hD0r hL1 hL1r hA hB hσ hCS1 hCS hcS hn0 (by rw [← hBS]; exact hseed) hTB hQS hQL hQT hDS hDL hDT hd hC' hcp hm0 hc0 bs hbs L hL n hn m hm ℓ hℓ M' hM' T hT E hE Qb hQb S0 hS0 W hWd STEP hSTEP A hAd N hN TS hTS BS hBS Bx hBx Bt hBt Bs hBs KT hKT TT1 hTT1 qq hqq
  have hTR : n0 ≤ I.n → ∀ j, j < NTr I D0 L1 bb → ∀ cur, cur ≤ zN0 I + j * TS → ∀ σ0,
      TC I W (I.n / D0) (I.n / D0 / L1) r (STEPv I d C' cp) cur σ0 → σ0 44 = 0 →
      PSHT W (TRIAL k Dl R0 r PS PL PT) (· = σ0)
        (TPost I W (I.n / D0) (I.n / D0 / L1) r (STEPv I d C' cp) cur TS σ0) f44 (fun _ => qq) KT TT1 := by
    rw [hℓn, hmn', hNtr, ← hSTEP, ← hn]; exact hTR'

  have hC'1 : 1 ≤ C' := by omega
  have hsmall : I.n < n0 → qT.eval (bitSize (encListQ (JQ I ∅ (fun _ => False)))) ≤ E - 1 := fun _ =>
    le_trans (peval_mono qT (bitSize_JQ I ∅ (fun _ => False))) (by rw [← hbs, ← hQb]; omega)
  have hmain := main_ht I W d C' cp D0 L1 r bb n0 k Dl R0 PS PL PT pT qT TTf hC'1 (by rw [← hbs, ← hE]; omega)
    (by unfold WOK; omega) (by rw [← hSTEP]; omega) hD01 hL11 (by rw [← hn]; omega) hbb1
    (by rw [hNtr, hℓn]; omega) (by omega) (by omega) qq hqq0 hqq1 KT TT1 TS hTR hTB (E - 1) hsmall
    (fun _ => by rw [← hSTEP]; omega) (fun _ => by omega) (fun _ => by rw [← hSTEP]; omega) Bs
    (fun h => by rw [hBs, if_pos h])
  rw [hNtr] at hmain

  obtain ⟨M_, hM_⟩ : ∃ x, x = C' * (bs + 1) ^ d + 4 * bs + m0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x, x = BS + A * (Bx + 1) + Bt + 1 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by omega
  obtain ⟨cT, cK⟩ := trial_cost I k Dl R0 r m ℓ PS PL PT BS Bx Bt M_ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hAk, ← hY, ← hTT1] at cT
  rw [hAk, ← hY, ← hKT] at cK
  obtain ⟨cM, cKM⟩ := main_cost I d C' D0 L1 n0 PT Bs N TT1 KT Y M_ (by omega) (by omega)
    (by rw [← hbs, ← hE]; omega) (by omega) (by rw [← hbs]; omega) (by rw [hℓn]; omega) (by omega) (by omega)
    (by omega) cT cK hY1

  obtain ⟨σ, hσd⟩ : ∃ x : ℝ, x = 2 - 1 / ((D0 * L1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨hσ1, hσT, hσC⟩ := sigma_props (D0 * L1) (by omega) C1 hσ
  rw [← hσd] at hσ1 hσT hσC
  obtain ⟨B, hBd⟩ : ∃ x, x = budget (pB C' d m0 (bb * 2 ^ (D0 * L1)) n0 pS pL pT) (encList I) (σ ^ I.n) := ⟨_, rfl⟩
  have hGB : M_ ^ 19 * ((N + 1) * Y + Bs + 1) ≤ B := by
    obtain ⟨e1, e2, e3, e4⟩ := exp_bounds r D0 L1 bb k I.n CS C1 σ hr1 hD01 hL11 (by omega) hCS1 hCS.le hC1
      hC2.le (by omega) hbb hσ1 hσT hσC hA hB
    rw [hℓn] at e1 e3 e4
    rw [hℓn, hmn', hmMp, show ((k : ℝ)) ^ M' = ((A : ℕ) : ℝ) by rw [hAd]; push_cast; rfl] at e2
    have hσn : 1 ≤ σ ^ I.n := one_le_pow₀ hσ1
    have hBs' := bs_lem Bs I.n n0 ((pT.eval Qb : ℕ) : ℝ) σ (((pT.eval Qb : ℕ) : ℝ) * (2 * 2 ^ (I.n - 0)))
      (by positivity) hσn (fun h => by
        rw [hBs, if_pos h]
        have := budgetT_le I ∅ (fun _ => False) pT 0 (Nat.zero_le _) (Nat.zero_le _)
        rw [← hbs, ← hQb] at this
        exact le_trans (by exact_mod_cast this) (ceil_le_add _ (by positivity)))
      (by simp) (fun h => by rw [hBs, if_neg h])
    have hBSr : (BS : ℝ) ≤ ((pS.eval bs : ℕ) : ℝ) * CS ^ I.n + 1 := by
      rw [hBS, budget, ← hbs]; exact ceil_le_add _ (by positivity)
    have hBxr : (Bx : ℝ) ≤ ((pL.eval (2 * bs) : ℕ) : ℝ) * C1 ^ I.n + 1 := by
      rw [hBx, ← hbs]; exact ceil_le_add _ (by positivity)
    have hBtr : (Bt : ℝ) ≤ ((pT.eval Qb : ℕ) : ℝ) * (2 * 2 ^ (I.n - r * ℓ)) + 1 := by
      rw [hBt, ← hbs, ← hQb]; exact ceil_le_add _ (by positivity)
    have hG := G_bound I.n ℓ bb A BS Bx Bt Bs n0 ((pS.eval bs : ℕ) : ℝ) ((pL.eval (2 * bs) : ℕ) : ℝ)
      ((pT.eval Qb : ℕ) : ℝ) CS C1 σ ((bb : ℝ) * 2 ^ (D0 * L1)) (2 ^ (I.n - r * ℓ)) (by positivity)
      (by positivity) (by positivity) (by linarith) hC1 hσ1 hbb1 hBSr hBxr hBtr (by positivity) e1 e2 e3 e4 hBs'
    have hRv := Rv_le I.n bs (bb * 2 ^ (D0 * L1)) n0 (pS.eval bs) (pL.eval (2 * bs)) (pT.eval Qb) (by omega)
    have hG2 : (((N + 1) * Y + Bs + 1 : ℕ) : ℝ) ≤ σ ^ I.n *
        (((bs + 2) * (bb * 2 ^ (D0 * L1)) * (pS.eval bs + pL.eval (2 * bs) + 2 * pT.eval Qb + 5) +
          2 ^ n0 * (2 * pT.eval Qb + 2) : ℕ) : ℝ) := by
      have e : (((N + 1) * Y + Bs + 1 : ℕ) : ℝ) =
          ((((I.n + 1) * bb ^ (ℓ + 1) + 1) * (BS + A * (Bx + 1) + Bt + 1) + Bs + 1 : ℕ) : ℝ) := by
        rw [hN, hY, hn]
      rw [e]
      refine le_trans hG (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hRv) (by positivity))
      push_cast; ring
    have hPe : (pB C' d m0 (bb * 2 ^ (D0 * L1)) n0 pS pL pT).eval (bitSize (encList I)) =
        M_ ^ 19 * ((bs + 2) * (bb * 2 ^ (D0 * L1)) * (pS.eval bs + pL.eval (2 * bs) + 2 * pT.eval Qb + 5) +
          2 ^ n0 * (2 * pT.eval Qb + 2)) := by
      rw [pB_eval, MpolyB_eval, RpolyB_eval, ← hbs, ← hQb, hM_]
    rw [hBd, budget, hPe]
    exact budget_fin M_ _ _ (σ ^ I.n) (by positivity) hG2

  have hgrow : growL proPre (2 ^ (bitSize (encList I) + 8)) < 2 ^ W := by
    have h := growL_le_pow proPre (2 ^ (bitSize (encList I) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    have : 2 ^ 55 = 36028797018963968 := by norm_num
    rw [this, ← hbs]; omega
  have hqW : W ≤ (qB C' d bb k c0).eval (bitSize (encList I)) := by
    rw [qB_eval, ← hbs]
    have h1 : bb * (ℓ + 1) ≤ bb * (bs + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : k * M' ≤ k * bs := Nat.mul_le_mul_left _ (by omega)
    have h3 : C' * (bs + 1) ^ d = E := hE.symm
    omega
  have hx : 1 ≤ (encList I).length := by omega
  have hIW : bitSize (encList I) ≤ W := by omega
  have hTm := cM.trans hGB
  have hKm := cKM.trans hGB
  have hQ1 : ∀ σ', QM I W σ' → ∃ out : List ℤ, out.length ≤ 1 ∧ PostS W out σ' :=
    fun σ' ⟨b, _, hp⟩ => ⟨[b], by simp, hp⟩
  rw [← hσd, ← hBd]
  refine ⟨?_, ?_, ?_⟩
  · have hS := hmain.mono (fun _ h => h) hQ1 (goodPot_inv16 W _) (goodPot_inv16 W _) (Inv16.const _)
      (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl
    exact (top_PT _ (encList I) W _ _ 1 B (· = [1]) _ (qB C' d bb k c0) hx hgrow hS hTm hKm hIW hqW).1
  · intro hcol
    have hS := hmain.mono (fun _ h => h) hQ1 (goodPot_inv16 W _) (goodPot_inv16 W _) (Inv16.const _)
      (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl
    have htop := (top_PT _ (encList I) W _ _ 1 B (· = [1]) _ (qB C' d bb k c0) hx hgrow hS hTm hKm hIW hqW).2
    refine le_trans ?_ htop
    by_cases hn0' : n0 ≤ I.n
    · rw [if_pos hn0']
      have hq : qq = q0 ^ (ℓ + 1) := by rw [hqq, if_pos hcol]
      have hle : (I.n : ℝ) ≤ qq * N := by
        rw [hq, hN, hn]; exact yes_lem q0 bb I.n ℓ hqbb hq00
      linarith [one_sub_pow_le qq N I.n hqq0 hqq1 hle]
    · rw [if_neg hn0', if_pos hcol]
  · intro hcol
    have hS0 := PSHT.post_const hmain (goodPot W (· = [0])) (goodPot_inv16 W _) 1 (fun σ' ⟨b, hb, hp⟩ => by
      have hb0 : b = 0 := by
        rcases hb with h | ⟨_, h⟩
        · exact h
        · exact absurd h hcol
      subst hb0
      unfold goodPot; rw [if_pos ⟨[0], hp, rfl⟩])
    have hS := hS0.mono (fun _ h => h) hQ1 (goodPot_inv16 W _) (goodPot_inv16 W _) (Inv16.const _)
      (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl le_rfl
    have htop := (top_PT _ (encList I) W _ _ 1 B (· = [0]) 1 (qB C' d bb k c0) hx hgrow hS hTm hKm hIW hqW).2
    unfold zeroErr; linarith

end KColoringFaster.ListBootstrap.BS
end


section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem q0_facts (k r : ℕ) (β : ℝ) (hk : 1 ≤ k) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hrX : 4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r + 1 ≤ 2 ^ (r - 1)) :
    let q0 := (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8
    0 < q0 ∧ q0 ≤ 1 / 4 ∧ 1 ≤ ⌈1 / q0⌉₊ ∧ ⌈1 / q0⌉₊ ≤ 2 ^ (r - 1) ∧ 1 ≤ q0 * ⌈1 / q0⌉₊ := by
  intro q0
  have hq0p : 0 < q0 := by positivity
  have hinv : 1 / q0 = 4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r := by
    have h1 : (1 / 4 : ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h2 : (3 / 4 : ℝ) ^ r * (4 / 3) ^ r = 1 := by rw [← mul_pow]; norm_num
    have h3 : q0 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r) = 1 := by
      show (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r) = 1
      calc (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r)
          = ((1 / 4 : ℝ) ^ k * 4 ^ k) * ((3 / 4 : ℝ) ^ r * (4 / 3) ^ r) * (β / β) := by ring
        _ = 1 := by rw [h1, h2, div_self hβ.ne']; ring
    exact (eq_one_div_of_mul_eq_one_right h3).symm
  refine ⟨hq0p, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
      calc (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 4 := by norm_num
    have h2 : (3 / 4 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    show (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 ≤ 1 / 4
    have h3 : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
    have h4 : (0 : ℝ) ≤ (3 / 4) ^ r := by positivity
    have : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r ≤ 1 / 4 := by nlinarith
    have : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) ≤ 1 / 4 := by nlinarith
    linarith
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  · have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / q0 by positivity)
    rw [hinv] at h
    have : (⌈1 / q0⌉₊ : ℝ) < 2 ^ (r - 1) := by rw [hinv]; linarith
    exact_mod_cast this.le
  · have h := Nat.le_ceil (1 / q0)
    rw [div_le_iff₀ hq0p] at h
    linarith

theorem bootstrap_final (k : ℕ) (hk : 3 ≤ k) (β₀ : ℝ) (hβ₀ : 0 < β₀) (Δ₁ : ℕ) (CS : ℝ)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (cS : ℝ) (hcS : 0 < cS)
    (hLD : ∀ α Δ : ℝ, 0 < α → α ≤ 1 → 0 < Δ → ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr)
    (hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) := by
  obtain ⟨PT, pT, qT, hTB⟩ := hTB
  have hTB' : RandDecidesBy PT pT qT encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TTf
      (expErr 1) zeroErr := hTB
  have hβ : 0 < min β₀ 1 := lt_min hβ₀ one_pos
  have hβ1 : min β₀ 1 ≤ 1 := min_le_right _ _
  obtain ⟨r, hr1, hrX⟩ := r_exists (4 ^ k * 64 / min β₀ 1) (by positivity)
  obtain ⟨hq0p, hq01, hbb1, hbb, hqbb⟩ := q0_facts k r (min β₀ 1) (by omega) hβ hβ1 hrX
  obtain ⟨q0, hq0d⟩ : ∃ q0 : ℝ, q0 = (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (min β₀ 1 / 8) / 8 := ⟨_, rfl⟩
  rw [← hq0d] at hq0p hq01 hbb1 hbb hqbb
  obtain ⟨bb, hbbd⟩ : ∃ b, b = ⌈1 / q0⌉₊ := ⟨_, rfl⟩
  rw [← hbbd] at hbb1 hbb hqbb
  obtain ⟨R0, hR0d⟩ : ∃ R, R = ⌈4 / min β₀ 1⌉₊ := ⟨_, rfl⟩
  have hR0 : 4 / min β₀ 1 ≤ (R0 : ℝ) := by rw [hR0d]; exact Nat.le_ceil _
  have hR01 : 1 ≤ R0 := by
    have : (1 : ℝ) ≤ 4 / min β₀ 1 := by rw [le_div_iff₀ hβ]; linarith
    have : (1 : ℝ) ≤ R0 := by linarith
    exact_mod_cast this
  have hDl1 : 1 ≤ r * (1 + 4 * (k * Δ₁)) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨C0, hC02, PL, pL, qL, hLdec⟩ := hLD (1 / (R0 : ℝ)) ((r * (1 + 4 * (k * Δ₁)) : ℕ) : ℝ)
    (by have : (0 : ℝ) < R0 := by exact_mod_cast hR01
        positivity)
    (by rw [div_le_one (by exact_mod_cast hR01)]; exact_mod_cast hR01)
    (by exact_mod_cast hDl1)
  have hC0 : 0 < C0 := C_pos (k := k) (by omega) (by rw [div_le_one (by exact_mod_cast hR01)]; exact_mod_cast hR01)
    (by positivity) hLdec
  have hC1 : 1 ≤ max C0 1 := le_max_right _ _
  have hC2 : max C0 1 < 2 := max_lt hC02 (by norm_num)
  have hdec1 := rdb_mono hLdec (T' := fun J => (max C0 1) ^ J.n)
    (fun J => pow_le_pow_left₀ hC0.le (le_max_left _ _) _)
  obtain ⟨D0, hD0A, hD01, hD0B⟩ := D0_exists (2 ^ r * (k : ℝ) ^ (r + 1)) (max C0 1) (by positivity) hC1 hC2
    (⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ + r + 1)
  have hD0 : 4 * (r + 1) / min β₀ 1 ≤ (D0 : ℝ) := by
    have h1 := Nat.le_ceil (4 * ((r : ℝ) + 1) / min β₀ 1)
    have h2 : ((⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ : ℕ) : ℝ) ≤ D0 := by
      exact_mod_cast (show ⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ ≤ D0 by omega)
    linarith
  obtain ⟨L1, hL1A, hL11, hL1T, hL1σ⟩ := L1_exists r D0 CS (max C0 1) hr1 hD01 hCS1 hCS hC2
    (⌈(r : ℝ) / (2 * q0)⌉₊ + r)
  have hL1 : (r : ℝ) / (2 * q0) ≤ (L1 : ℝ) := by
    have h1 := Nat.le_ceil ((r : ℝ) / (2 * q0))
    have h2 : ((⌈(r : ℝ) / (2 * q0)⌉₊ : ℕ) : ℝ) ≤ L1 := by exact_mod_cast (show _ ≤ L1 by omega)
    linarith
  refine ⟨1 / ((D0 * L1 : ℕ) : ℝ), by
    have : (0 : ℝ) < ((D0 * L1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    positivity, ?_⟩
  rintro ⟨PS, pS, qS, hseed⟩
  refine ⟨(mainP (MAIN (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1)
      ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (CPof PS + CPof PL + CPof PT) D0 L1 r bb (D0 * L1 + ⌈1 / cS⌉₊ + 1) k (r * (1 + 4 * (k * Δ₁))) R0
      PS PL PT).code).compile 0,
    pB ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1)
      (3 * (PS.length + PL.length + PT.length) + (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1) +
        r * (1 + 4 * (k * Δ₁)) + k + r + (D0 * L1 + ⌈1 / cS⌉₊ + 1) + 4296)
      (bb * 2 ^ (D0 * L1)) (D0 * L1 + ⌈1 / cS⌉₊ + 1) pS pL pT,
    qB ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1) bb k
      ((CPof PS + CPof PL + CPof PT) + (D0 * L1 + ⌈1 / cS⌉₊ + 1) + r + D0 + L1 + bb + R0 +
        r * (1 + 4 * (k * Δ₁)) + k + 1000), fun I hI => ?_⟩
  exact inst_ok k Δ₁ r D0 L1 bb R0 (D0 * L1 + ⌈1 / cS⌉₊ + 1) (max qS.natDegree (max qL.natDegree qT.natDegree))
    (qS.eval 1 + qL.eval 1 + qT.eval 1) _ _ _ _ _ _ β₀ CS cS (max C0 1) q0 PS PL PT pS qS pL qL pT qT I hI hk hβ₀
    hr1 hbb1 hbb hqbb hq0p.le hq01 hq0d hR0 hR01 hC1 hC2 rfl hdec1 hD0 (by omega) hL1 (by omega) hL1T hD0B hL1σ
    hCS1 hCS hcS rfl (hseed I hI) hTB' (by omega) (by omega) (by omega) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)) rfl rfl rfl
    rfl rfl

end KColoringFaster.ListBootstrap.BS
end


open Classical
open KColoringFaster.ListBootstrap
open CongruencyTU

theorem solution (k : ℕ) (hk : 3 ≤ k) (β₀ : ℝ) (hβ₀ : 0 < β₀) (Δ₁ : ℕ) (CS : ℝ)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (cS : ℝ) (hcS : 0 < cS)
    (hLD : ∀ α Δ : ℝ, 0 < α → α ≤ 1 → 0 < Δ → ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr)
    (hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) :=
  KColoringFaster.ListBootstrap.BS.bootstrap_final k hk β₀ hβ₀ Δ₁ CS hCS1 hCS cS hcS hLD hTB
