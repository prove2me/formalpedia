-- Prove2me | solution 1 for CorruptRobustRL.Supervised.Supplement.theoremC_1_refined_regret
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:01:10.485094+00:00
-- url     : https://prove2.me/submissions/95607798-12f1-43ee-9982-9efc2979a19b

import Definitions.hex_fb.hex_ab.Def_CorruptRobustRL_Supervised_Supplement_ClippedErrors
import Definitions.hex_7d.hex_40.Def_CorruptRobustRL_Supervised_Supplement_EstimateRanges
import Definitions.hex_98.hex_f6.Def_CorruptRobustRL_Supervised_Supplement_VISupervisor
import Definitions.hex_db.hex_4e.Def_CorruptRobustRL_Supervised_Supplement_ValidBonus
import Definitions.hex_99.hex_15.Def_CorruptRobustRL_Supervised_Supplement_Framework

open CorruptRobustRL
open CorruptRobustRL.Supervised
open CorruptRobustRL.Supervised.Supplement
set_option maxHeartbeats 0

theorem solution
    {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Nonempty A]
    (M : NominalMDP X A) (H : ℕ) (hH : 1 ≤ H) (hM : M.IsNominal)
    (K : ℕ) (T : Fin K → QSupervisor X A) (π : Fin K → Mixture X A)
    (m : Fin K → ModelEst X A) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hπ : ∀ k, (π k).IsMixture) (hframework : ∀ k, HasFramework M H (T k) (π k) ρ)
    (hranges : ∀ k, HasEstimateRanges H (m k))
    (hvi : ∀ k, IsVISupervisor H (T k) (m k))
    (hbonus : ∀ k, HasValidBonus M H (m k)) :
    let checkedSum := ∑ k, mixExpect M H (π k) (checkError M (m k) H)
    let squaredSum := ∑ k, mixExpect M H (π k) (fun _ x a => tildeError M (m k) H x a)
    let loss := ∑ k, (Vstar0 M H - mixValue M H (π k))
    loss ≤ (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * checkedSum +
      81 * (Real.exp 1) ^ 3 * (H : ℝ) * ρ * squaredSum ∧
    loss ≤ 81 * (Real.exp 1) ^ 3 * (H : ℝ) * ρ * (checkedSum + squaredSum) := by
      (
      intro checkedSum squaredSum loss
      have tp_snoc : ∀ (σ : DetPolicy X A) (n : ℕ) (s : Fin (n+1) → X) (y : X),
          trajProb M (n+2) σ (Fin.snoc s y) = trajProb M (n+1) σ s *
            M.pstar (s (Fin.last n)) (σ n (s (Fin.last n))) y := by
        intro σ n s y
        unfold trajProb
        have h1 : ∀ k (hk : k < n + 2) (hk' : k < n + 1), (Fin.snoc s y : Fin (n+2) → X) ⟨k, hk⟩ = s ⟨k, hk'⟩ := by
          intro k hk hk'
          simp [Fin.snoc, hk']
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro t _
          rw [Fin.snoc_castSucc]
          simp only [Fin.val_castSucc]
          split_ifs with ht
          · rfl
          · rw [h1 _ _ (by omega)]
        · simp only [Fin.val_last, Fin.snoc_last, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
          rw [h1 _ _ (by omega)]
          rfl
      have sum_snoc : ∀ (n : ℕ) (F : (Fin (n+1) → X) → ℝ), ∑ s, F s = ∑ s : Fin n → X, ∑ y, F (Fin.snoc s y) := by
        intro n F
        rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      have hP : ∀ x a, (∀ y, 0 ≤ M.pstar x a y) ∧ ∑ y, M.pstar x a y = 1 := fun x a => hM.2.1 x a
      have occ_ext : ∀ (σ : DetPolicy X A) (n t : ℕ) (x : X) (a : A), t < n + 1 →
          occ M (n+2) σ t x a = occ M (n+1) σ t x a := by
        intro σ n t x a ht
        unfold occ
        rw [dif_pos (by omega), dif_pos ht, sum_snoc]
        apply Finset.sum_congr rfl
        intro s _
        have hk : ∀ y, (Fin.snoc s y : Fin (n+2) → X) ⟨t, by omega⟩ = s ⟨t, ht⟩ := by
          intro y; simp [Fin.snoc, ht]
        simp only [hk, tp_snoc]
        split_ifs
        · rw [← Finset.mul_sum, (hP _ _).2, mul_one]
        · simp
      have occ_top : ∀ (σ : DetPolicy X A) (n : ℕ) (y : X),
          occ M (n+2) σ (n+1) y (σ (n+1) y) =
            ∑ x, occ M (n+1) σ n x (σ n x) * M.pstar x (σ n x) y := by
        intro σ n y
        unfold occ
        rw [dif_pos (show n + 1 < n + 2 by omega)]
        simp only [dif_pos (show n < n + 1 by omega)]
        rw [sum_snoc]
        simp only [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        have hk : ∀ z, (Fin.snoc s z : Fin (n+2) → X) ⟨n+1, by omega⟩ = z := by
          intro z; simp [Fin.snoc]
        simp only [hk, tp_snoc, and_true]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        rw [Finset.sum_eq_single (s ⟨n, by omega⟩)]
        · simp; left; rfl
        · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
        · simp
      have tp_nonneg : ∀ (σ : DetPolicy X A) (s : Fin H → X), 0 ≤ trajProb M H σ s := by
        intro σ s
        unfold trajProb
        apply Finset.prod_nonneg
        intro t _
        split_ifs
        · exact hM.1.1 _
        · exact (hP _ _).1 _
      have mix_nonneg : ∀ k (g : ℕ → X → A → ℝ), (∀ t x a, 0 ≤ g t x a) →
          0 ≤ mixExpect M H (π k) g := by
        intro k g hg
        unfold mixExpect expectDet
        apply Finset.sum_nonneg; intro i _
        apply mul_nonneg ((hπ k).1 i)
        apply Finset.sum_nonneg; intro s _
        exact mul_nonneg (tp_nonneg _ s) (Finset.sum_nonneg (fun t _ => hg _ _ _))
      have hgapMin : 0 ≤ gapMin M H := by
        unfold gapMin
        split_ifs with hne
        · have hm := Finset.min'_mem _ hne
          unfold positiveGaps at hm
          exact le_of_lt (Finset.mem_filter.1 hm).2
        · exact le_refl _
      have hHpos : (0:ℝ) < H := by exact_mod_cast hH
      have clip_nonneg : ∀ x ε : ℝ, 0 ≤ ε → 0 ≤ clip x ε := by
        intro x ε hε; unfold clip; split_ifs with h
        · linarith
        · exact le_refl _
      have hC : 0 ≤ checkedSum := by
        apply Finset.sum_nonneg; intro k _
        apply mix_nonneg; intro t x a
        unfold checkError
        apply clip_nonneg
        unfold checkedGap
        apply div_nonneg _ (by norm_num)
        exact le_trans (div_nonneg hgapMin (by positivity)) (le_max_left _ _)
      have hS : 0 ≤ squaredSum := by
        apply Finset.sum_nonneg; intro k _
        apply mix_nonneg; intro t x a
        unfold tildeError
        apply clip_nonneg
        unfold lowGap
        exact div_nonneg hgapMin (by positivity)
      have he : (1:ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1:ℝ); linarith
      have hHρ : (1:ℝ) ≤ (H:ℝ) * ρ := by
        have : (1:ℝ) ≤ H := by exact_mod_cast hH
        nlinarith
      have hcoef : 4 + 40 * Real.exp 1 * (H : ℝ) * ρ ≤ 81 * (Real.exp 1) ^ 3 * (H : ℝ) * ρ := by
        have h3 : Real.exp 1 ≤ Real.exp 1 ^ 3 := by
          calc Real.exp 1 = Real.exp 1 * 1 * 1 := by ring
            _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr
            _ = Real.exp 1 ^ 3 := by ring
        have : 0 ≤ (H:ℝ) * ρ := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h3 this, mul_le_mul_of_nonneg_right he this]
      have occ_indep : ∀ (σ : DetPolicy X A) (n t : ℕ) (x : X) (a : A), t < n + 1 →
          occ M (n+1) σ t x a = occ M (t+1) σ t x a := by
        intro σ n
        induction n with
        | zero => intro t x a ht; have : t = 0 := by omega
                  subst this; rfl
        | succ n ih =>
          intro t x a ht
          rcases Nat.lt_or_ge t (n+1) with h | h
          · rw [occ_ext σ n t x a h, ih t x a h]
          · have : t = n + 1 := by omega
            subst this; rfl
      have d0 : ∀ (σ : DetPolicy X A) (x : X), occ M 1 σ 0 x (σ 0 x) = M.p0 x := by
        intro σ x
        unfold occ
        rw [dif_pos (by norm_num), sum_snoc]
        simp [trajProb, Fin.snoc]
      have dsucc : ∀ (σ : DetPolicy X A) (t : ℕ) (y : X),
          occ M (t+2) σ (t+1) y (σ (t+1) y) = ∑ x, occ M (t+1) σ t x (σ t x) * M.pstar x (σ t x) y :=
        fun σ t y => occ_top σ t y
      have F1 : ∀ (σ : DetPolicy X A) (g : ℕ → X → A → ℝ), expectDet M H σ g =
          ∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) σ t x (σ t x) * g t x (σ t x) := by
        intro σ g
        unfold expectDet
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        have hH' : H = (H - 1) + 1 := by omega
        have e1 : ∀ x, occ M ((t:ℕ)+1) σ t x (σ t x) = occ M H σ t x (σ t x) := by
          intro x
          have := occ_indep σ (H-1) t x (σ t x) (by omega)
          rw [← this, ← hH']
        simp_rw [e1]
        unfold occ
        simp only [dif_pos t.isLt, and_true]
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_ite_eq]
        simp
      have PDL : ∀ σ : DetPolicy X A, Vstar0 M H - value M H σ =
          expectDet M H σ (fun t x a => stageGap M H t x a) := by
        intro σ
        unfold value
        rw [F1, F1]
        simp only [Fin.sum_univ_eq_sum_range (fun t => ∑ x, occ M (t+1) σ t x (σ t x) * stageGap M H t x (σ t x)),
          Fin.sum_univ_eq_sum_range (fun t => ∑ x, occ M (t+1) σ t x (σ t x) * M.rstar x (σ t x))]
        have key : ∀ t, ∑ x, occ M (t+1) σ t x (σ t x) * stageGap M H t x (σ t x) =
            (∑ x, occ M (t+1) σ t x (σ t x) * Vstar M H t x -
              ∑ x, occ M (t+1+1) σ (t+1) x (σ (t+1) x) * Vstar M H (t+1) x) -
            ∑ x, occ M (t+1) σ t x (σ t x) * M.rstar x (σ t x) := by
          intro t
          simp_rw [dsucc σ t, Finset.sum_mul]
          rw [Finset.sum_comm (f := fun y x => occ M (t + 1) σ t x (σ t x) * M.pstar x (σ t x) y * Vstar M H (t + 1) y)]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          unfold stageGap Qstar
          simp only [mul_assoc, ← Finset.mul_sum]
          ring
        simp_rw [key]
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub' (fun t => ∑ x, occ M (t+1) σ t x (σ t x) * Vstar M H t x)]
        have hVH : ∀ x, Vstar M H H x = 0 := by intro x; simp [Vstar, VstarRem]
        simp only [hVH, mul_zero, Finset.sum_const_zero, sub_zero, d0]
        unfold Vstar0; ring_nf
      have occ_concat : ∀ (σ u : DetPolicy X A) (h τ : ℕ) (x : X), τ ≤ h →
          occ M (τ+1) (concat σ h u) τ x (concat σ h u τ x) = occ M (τ+1) σ τ x (σ τ x) := by
        intro σ u h τ
        induction τ with
        | zero => intro x _; rw [d0, d0]
        | succ τ ih =>
          intro y hτ
          rw [dsucc, dsucc]
          apply Finset.sum_congr rfl
          intro x _
          have hc : concat σ h u τ x = σ τ x := by unfold concat; rw [if_pos (by omega)]
          rw [ih x (by omega), hc]
      have Vstar_sup : ∀ t < H, ∀ x, ∃ a, Vstar M H t x = Qstar M H t x a ∧
          ∀ b, Qstar M H t x b ≤ Vstar M H t x := by
        intro t ht x
        have hHt : H - t = (H - (t+1)) + 1 := by omega
        have hV : Vstar M H t x = Finset.univ.sup' Finset.univ_nonempty (fun a => Qstar M H t x a) := by
          unfold Vstar Qstar; rw [hHt]; rfl
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A)) (fun a => Qstar M H t x a)
        refine ⟨a, hV.trans ha, fun b => ?_⟩
        rw [hV]; exact Finset.le_sup' (fun a => Qstar M H t x a) (Finset.mem_univ b)
      have obj_le : ∀ k x a (V : X → ℝ), (∀ y, |V y| ≤ (H:ℝ)) →
          errorObjective M (m k) H x a V ≤ refinedError M (m k) H x a - 2 * (m k).b x a := by
        intro k x a V hV
        unfold refinedError
        have hbdd : BddAbove {v : ℝ | ∃ V : X → ℝ,
            (∀ y, |V y| ≤ (H : ℝ)) ∧ v = errorObjective M (m k) H x a V} := by
          refine ⟨∑ y, |(m k).p x a y - M.pstar x a y| * H, ?_⟩
          rintro v ⟨W, hW, rfl⟩
          unfold errorObjective
          have h1 : |∑ y, ((m k).p x a y - M.pstar x a y) * W y| ≤
              ∑ y, |(m k).p x a y - M.pstar x a y| * H := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW y) (abs_nonneg _)
          have h2 : 0 ≤ (∑ y, M.pstar x a y * (W y) ^ 2) / (H:ℝ)^2 :=
            div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg ((hP x a).1 y) (sq_nonneg _)) (sq_nonneg _)
          linarith
        have := le_csSup hbdd ⟨V, hV, rfl⟩
        linarith
      have tpn : ∀ (σ : DetPolicy X A) (n : ℕ) (s : Fin n → X), 0 ≤ trajProb M n σ s := by
        intro σ n s; unfold trajProb; apply Finset.prod_nonneg; intro t _; split_ifs
        · exact hM.1.1 _
        · exact (hP _ _).1 _
      have occ_nn : ∀ (σ : DetPolicy X A) n τ x a, 0 ≤ occ M n σ τ x a := by
        intro σ n τ x a; unfold occ; split_ifs
        · exact Finset.sum_nonneg (fun s _ => by split_ifs; exact tpn _ _ _; exact le_refl _)
        · exact le_refl _
      have occ_act : ∀ (σ : DetPolicy X A) n τ x a,
          occ M n σ τ x a = if σ τ x = a then occ M n σ τ x (σ τ x) else 0 := by
        intro σ n τ x a
        by_cases h : σ τ x = a
        · subst h; simp
        · rw [if_neg h]; unfold occ; split_ifs
          · apply Finset.sum_eq_zero; intro s _; rw [if_neg]; tauto
          · rfl
      have occH : ∀ (σ : DetPolicy X A) τ y a, τ < H → occ M (τ+1) σ τ y a = occ M H σ τ y a := by
        intro σ τ y a hτ
        have := occ_indep σ (H-1) τ y a (by omega)
        rw [← this]; congr 1; omega
      have hcpow : ∀ j ≤ H, (1 + 1/(H:ℝ))^j ≤ Real.exp 1 := by
        intro j hj
        have h0 : 0 ≤ 1/(H:ℝ) := by positivity
        calc (1 + 1/(H:ℝ))^j ≤ (1 + 1/(H:ℝ))^H := pow_le_pow_right₀ (by linarith) hj
          _ ≤ (Real.exp (1/(H:ℝ)))^H := by
              gcongr; have := Real.add_one_le_exp (1/(H:ℝ)); linarith
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      have hc'pow : ∀ j ≤ H, (1 + 2/(H:ℝ))^j ≤ Real.exp 1 ^ 2 := by
        intro j hj
        have h0 : 0 ≤ 2/(H:ℝ) := by positivity
        calc (1 + 2/(H:ℝ))^j ≤ (1 + 2/(H:ℝ))^H := pow_le_pow_right₀ (by linarith) hj
          _ ≤ (Real.exp (2/(H:ℝ)))^H := by
              gcongr; have := Real.add_one_le_exp (2/(H:ℝ)); linarith
          _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; field_simp; norm_num
      have hcp1 : ∀ j : ℕ, 1 ≤ (1 + 1/(H:ℝ))^j := fun j => one_le_pow₀ (by have : 0 ≤ 1/(H:ℝ) := (by positivity); linarith)
      have hc'p1 : ∀ j : ℕ, 1 ≤ (1 + 2/(H:ℝ))^j := fun j => one_le_pow₀ (by have : 0 ≤ 2/(H:ℝ) := (by positivity); linarith)
      have gnn : ∀ t < H, ∀ x a, 0 ≤ stageGap M H t x a := by
        intro t ht x a; obtain ⟨a', _, hb⟩ := Vstar_sup t ht x; unfold stageGap; linarith [hb a]
      have gmin_le : ∀ t < H, ∀ x a, 0 < stageGap M H t x a → gapMin M H ≤ stageGap M H t x a := by
        intro t ht x a hg
        have mem : stageGap M H t x a ∈ positiveGaps M H := by
          unfold positiveGaps
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(⟨t, ht⟩, x, a), rfl⟩, hg⟩
        unfold gapMin; rw [dif_pos ⟨_, mem⟩]; exact Finset.min'_le _ _ mem
      have VH : ∀ y, Vstar M H H y = 0 := by intro y; simp [Vstar, VstarRem]
      have alg1 : ∀ (h Ψ Q P : ℝ), 0 < h → h ≤ 1 → 0 ≤ Q → 0 ≤ P →
          Ψ ≤ Q + h/32*Ψ + (1+h)*P → Ψ ≤ (1+2*h)*(Q+P) := by
        intro h Ψ Q P h0 h1 hQ hP' hΨ
        have hq : 0 < 1 - h/32 := by linarith
        have key : (1 - h/32) * Ψ ≤ (1 - h/32) * ((1+2*h)*(Q+P)) := by
          nlinarith [mul_nonneg h0.le hQ, mul_nonneg h0.le hP', mul_nonneg (mul_nonneg h0.le h0.le) hQ,
            mul_nonneg (mul_nonneg h0.le h0.le) hP', mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) hP']
        exact le_of_mul_le_mul_left key hq
      have bell : ∀ k x b (U L : ℝ) (V1 V2 : X → ℝ),
          U ≤ (m k).r x b + (∑ y, (m k).p x b y * V1 y) + (m k).b x b →
          (m k).r x b + (∑ y, (m k).p x b y * V2 y) - (m k).b x b ≤ L →
          (∀ y, 0 ≤ V1 y - V2 y ∧ V1 y - V2 y ≤ H) → U - L ≤ H →
          U - L ≤ truncatedError M (m k) H x b + (1 + 1/(H:ℝ)) * ∑ y, M.pstar x b y * (V1 y - V2 y) := by
        intro k x b U L V1 V2 hup hlo hG hUL
        set G := fun y => V1 y - V2 y with hGdef
        have hob := obj_le k x b G (fun y => by rw [abs_of_nonneg (hG y).1]; exact (hG y).2)
        unfold errorObjective at hob
        have hsplit : ∑ y, (m k).p x b y * V1 y - ∑ y, (m k).p x b y * V2 y
            = ∑ y, ((m k).p x b y - M.pstar x b y) * G y + ∑ y, M.pstar x b y * G y := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro y _; simp only [hGdef]; ring
        have hsq : (∑ y, M.pstar x b y * (G y) ^ 2) / (H:ℝ)^2 ≤ (1/(H:ℝ)) * ∑ y, M.pstar x b y * G y := by
          rw [div_le_iff₀ (by positivity), Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_le_sum; intro y _
          have h0 := (hP x b).1 y
          have := (hG y).1; have := (hG y).2
          have hH0 : (H:ℝ) ≠ 0 := ne_of_gt hHpos
          field_simp
          nlinarith [mul_nonneg h0 (mul_nonneg (hG y).1 (sub_nonneg.2 (hG y).2))]
        have habs := le_abs_self (∑ y, ((m k).p x b y - M.pstar x b y) * G y)
        have hPG : 0 ≤ ∑ y, M.pstar x b y * G y :=
          Finset.sum_nonneg (fun y _ => mul_nonneg ((hP x b).1 y) (hG y).1)
        have hc0 : 0 ≤ (1 + 1/(H:ℝ)) * ∑ y, M.pstar x b y * G y := by positivity
        have hR : U - L ≤ refinedError M (m k) H x b + (1 + 1/(H:ℝ)) * ∑ y, M.pstar x b y * G y := by
          nlinarith
        unfold truncatedError
        rcases min_cases (H:ℝ) (refinedError M (m k) H x b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> linarith
      have hep : ∀ k, Vstar0 M H - mixValue M H (π k) ≤
          (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * mixExpect M H (π k) (checkError M (m k) H) := by
        intro k
        obtain ⟨hQS, hadm, hsup, hvr⟩ := hframework k
        have hs0 : 0 ≤ gapMin M H / (32 * (H:ℝ)^2) := div_nonneg hgapMin (by positivity)
        have Cnn : ∀ t x a, 0 ≤ checkError M (m k) H t x a := by
          intro t x a; unfold checkError; apply clip_nonneg; unfold checkedGap
          apply div_nonneg _ (by norm_num)
          exact le_trans (div_nonneg hgapMin (by positivity)) (le_max_left _ _)
        have clipb : ∀ t < H, ∀ x a, truncatedError M (m k) H x a ≤ checkError M (m k) H t x a +
            gapMin M H / (32 * (H:ℝ)^2) + stageGap M H t x a / (32 * (H:ℝ)) := by
          intro t ht x a
          have hg := gnn t ht x a
          have h1 : checkedGap M H t x a / 4 ≤ gapMin M H / (32 * (H:ℝ)^2) + stageGap M H t x a / (32 * (H:ℝ)) := by
            unfold checkedGap
            have e1 : gapMin M H / (32 * (H:ℝ)^2) = gapMin M H / (8 * (H:ℝ)^2) / 4 := by field_simp; ring
            have e2 : stageGap M H t x a / (32 * (H:ℝ)) = stageGap M H t x a / (8 * (H:ℝ)) / 4 := by field_simp; ring
            rw [e1, e2]
            have : 0 ≤ gapMin M H / (8 * (H:ℝ)^2) := div_nonneg hgapMin (by positivity)
            have : 0 ≤ stageGap M H t x a / (8 * (H:ℝ)) := div_nonneg hg (by positivity)
            rcases max_cases (gapMin M H / (8 * (H:ℝ)^2)) (stageGap M H t x a / (8 * (H:ℝ))) with ⟨h, _⟩ | ⟨h, _⟩ <;>
              rw [h] <;> linarith
          unfold checkError clip
          split_ifs with h
          · linarith [div_nonneg (gnn t ht x a) (show (0:ℝ) ≤ 32 * H by positivity)]
          · push_neg at h; linarith
        -- basic value facts
        have Vs_nn : ∀ τ ≤ H, ∀ y, 0 ≤ Vstar M H τ y := by
          intro τ hτ y
          rcases Nat.lt_or_ge τ H with h | h
          · obtain ⟨a, ha, _⟩ := Vstar_sup τ h y
            rw [ha]; linarith [((hadm τ h y).2 a).1, (hQS.1 τ h y a).2.2.1]
          · have : τ = H := by omega
            subst this; rw [VH]
        have Vbar_ge : ∀ τ < H, ∀ y, Vstar M H τ y ≤ (T k).Vbar H τ y := by
          intro τ hτ y
          obtain ⟨a, ha, _⟩ := Vstar_sup τ hτ y
          have hopt : a ∈ optActions M H τ y := by unfold optActions; simp [ha]
          have hact := (hadm τ hτ y).1 hopt
          unfold QSupervisor.Vbar; rw [if_pos hτ]
          linarith [((hadm τ hτ y).2 a).2, (hQS.2 τ hτ y).2 a hact]
        have Vlow_le : ∀ τ < H, ∀ y, (T k).Qlow τ y ((T k).ucb τ y) ≤ (T k).Vlow H τ y ∧
            (T k).Vlow H τ y ≤ Vstar M H τ y := by
          intro τ hτ y
          have hu := (hQS.2 τ hτ y).1
          have hne : ((T k).act τ y).Nonempty := ⟨_, hu⟩
          unfold QSupervisor.Vlow; rw [if_pos hτ, dif_pos hne]
          refine ⟨Finset.le_sup' _ hu, Finset.sup'_le _ _ (fun a _ => ?_)⟩
          obtain ⟨_, _, hb⟩ := Vstar_sup τ hτ y
          linarith [((hadm τ hτ y).2 a).1, hb a]
        have Vbar_le : ∀ τ y, (T k).Vbar H τ y ≤ H := by
          intro τ y; unfold QSupervisor.Vbar; split_ifs with h
          · exact (hQS.1 τ h _ _).2.1
          · exact hHpos.le
        have Gr : ∀ τ ≤ H, ∀ z, 0 ≤ (T k).Vbar H τ z - (T k).Vlow H τ z ∧
            (T k).Vbar H τ z - (T k).Vlow H τ z ≤ H := by
          intro τ hτ z
          rcases Nat.lt_or_ge τ H with h | h
          · have h1 := Vlow_le τ h z
            have h2 := Vbar_ge τ h z
            have h3 := Vbar_le τ z
            have h4 := (hQS.1 τ h z ((T k).ucb τ z)).2.2.1
            constructor <;> linarith [h1.1, h1.2]
          · have : τ = H := by omega
            subst this; simp [QSupervisor.Vbar, QSupervisor.Vlow, hHpos.le]
        have Dr : ∀ τ ≤ H, ∀ z, 0 ≤ (T k).Vbar H τ z - Vstar M H τ z ∧
            (T k).Vbar H τ z - Vstar M H τ z ≤ H := by
          intro τ hτ z
          rcases Nat.lt_or_ge τ H with h | h
          · have h2 := Vbar_ge τ h z
            have h3 := Vbar_le τ z
            have h4 := Vs_nn τ hτ z
            constructor <;> linarith
          · have : τ = H := by omega
            subst this; simp [QSupervisor.Vbar, VH, hHpos.le]
        have lowstar : ∀ τ < H, ∀ y a, (m k).r y a + (∑ z, (m k).p y a z * Vstar M H (τ+1) z) - (m k).b y a ≤
            Qstar M H τ y a := by
          intro τ hτ y a
          have hb := hbonus k τ hτ y a
          unfold ModelEst.dev at hb
          have e : ∑ z, ((m k).p y a z - M.pstar y a z) * Vstar M H (τ+1) z =
              ∑ z, (m k).p y a z * Vstar M H (τ+1) z - ∑ z, M.pstar y a z * Vstar M H (τ+1) z := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z _; ring
          rw [e] at hb
          unfold Qstar
          linarith [le_abs_self ((m k).r y a - M.rstar y a + (∑ z, (m k).p y a z * Vstar M H (τ+1) z -
            ∑ z, M.pstar y a z * Vstar M H (τ+1) z))]
        have Phi : ∀ t < H, ∀ x b, (T k).Qbar t x b - Qstar M H t x b ≤ truncatedError M (m k) H x b +
            (1 + 1/(H:ℝ)) * ∑ y, M.pstar x b y * ((T k).Vbar H (t+1) y - Vstar M H (t+1) y) := by
          intro t ht x b
          apply bell k x b _ _ _ _ (((hvi k t ht x b).1).trans (min_le_right _ _)) (lowstar t ht x b)
            (Dr (t+1) (by omega))
          linarith [(hQS.1 t ht x b).2.1, (hQS.1 t ht x b).2.2.1, ((hadm t ht x).2 b).1]
        have Grec : ∀ τ < H, ∀ y, (T k).Vbar H τ y - (T k).Vlow H τ y ≤
            (1 + 2/(H:ℝ)) * (checkError M (m k) H τ y ((T k).ucb τ y) + gapMin M H / (32 * (H:ℝ)^2) +
              ∑ z, M.pstar y ((T k).ucb τ y) z * ((T k).Vbar H (τ+1) z - (T k).Vlow H (τ+1) z)) := by
          intro τ hτ y
          set a := (T k).ucb τ y with ha
          have hb := bell k y a ((T k).Qbar τ y a) ((T k).Qlow τ y a) ((T k).Vbar H (τ+1)) ((T k).Vlow H (τ+1))
            (((hvi k τ hτ y a).1).trans (min_le_right _ _)) ((le_max_right _ _).trans (hvi k τ hτ y a).2)
            (Gr (τ+1) (by omega))
            (by linarith [(hQS.1 τ hτ y a).2.1, (hQS.1 τ hτ y a).2.2.1])
          have hcl := clipb τ hτ y a
          have hVb : (T k).Vbar H τ y = (T k).Qbar τ y a := by unfold QSupervisor.Vbar; rw [if_pos hτ]
          have hgΨ : stageGap M H τ y a ≤ (T k).Qbar τ y a - (T k).Qlow τ y a := by
            unfold stageGap; linarith [Vbar_ge τ hτ y, ((hadm τ hτ y).2 a).1]
          have hGΨ := (Vlow_le τ hτ y).1
          have hPnn : 0 ≤ ∑ z, M.pstar y a z * ((T k).Vbar H (τ+1) z - (T k).Vlow H (τ+1) z) :=
            Finset.sum_nonneg (fun z _ => mul_nonneg ((hP y a).1 z) (Gr (τ+1) (by omega) z).1)
          have hh : (0:ℝ) < 1/(H:ℝ) := by positivity
          have hh1 : 1/(H:ℝ) ≤ 1 := by rw [div_le_one hHpos]; exact_mod_cast hH
          have e32 : stageGap M H τ y a / (32 * (H:ℝ)) = (1/(H:ℝ))/32 * stageGap M H τ y a := by
            field_simp
          have key := alg1 (1/(H:ℝ)) ((T k).Qbar τ y a - (T k).Qlow τ y a)
            (checkError M (m k) H τ y a + gapMin M H / (32 * (H:ℝ)^2)) _ hh hh1
            (by linarith [Cnn τ y a]) hPnn (by nlinarith)
          have e2 : (1:ℝ) + 2 * (1/(H:ℝ)) = 1 + 2/(H:ℝ) := by ring
          rw [e2] at key
          linarith
        have Drec : ∀ τ < H, ∀ y, (T k).Vbar H τ y - Vstar M H τ y ≤
            checkError M (m k) H τ y ((T k).ucb τ y) + gapMin M H / (32 * (H:ℝ)^2) +
              (1 + 1/(H:ℝ)) * ∑ z, M.pstar y ((T k).ucb τ y) z * ((T k).Vbar H (τ+1) z - Vstar M H (τ+1) z) := by
          intro τ hτ y
          set a := (T k).ucb τ y with ha
          have hΦ := Phi τ hτ y a
          have hcl := clipb τ hτ y a
          have hVb : (T k).Vbar H τ y = (T k).Qbar τ y a := by unfold QSupervisor.Vbar; rw [if_pos hτ]
          have hg := gnn τ hτ y a
          have hg2 : stageGap M H τ y a / (32 * (H:ℝ)) ≤ stageGap M H τ y a := by
            rw [div_le_iff₀ (by positivity)]
            have : (1:ℝ) ≤ H := by exact_mod_cast hH
            nlinarith
          unfold stageGap at hg hg2 hcl
          linarith
        have gdec : ∀ t < H, ∀ x b, b ∈ QSupervisor.plaus (T k) t x →
            stageGap M H t x b ≤ ((T k).Vbar H t x - (T k).Vlow H t x) +
              ((T k).Qbar t x b - Qstar M H t x b) := by
          intro t ht x b hb
          simp only [QSupervisor.plaus, Finset.mem_filter] at hb
          have hu := (hQS.2 t ht x).1
          have hne : ((T k).act t x).Nonempty := ⟨_, hu⟩
          have hVl : (T k).Vlow H t x ≤ (T k).Qbar t x b := by
            unfold QSupervisor.Vlow; rw [if_pos ht, dif_pos hne]
            exact Finset.sup'_le _ _ (fun a ha => hb.2 a ha)
          unfold stageGap; linarith [Vbar_ge t ht x]
        obtain ⟨Rr, Rr0, RrS⟩ : ∃ Rr : ℕ → X → ℝ, (∀ x, Rr 0 x = 0) ∧ ∀ n x, Rr (n+1) x =
            checkError M (m k) H (H-(n+1)) x ((T k).ucb (H-(n+1)) x) +
              ∑ y, M.pstar x ((T k).ucb (H-(n+1)) x) y * Rr n y :=
          ⟨fun n => Nat.rec (fun _ => (0:ℝ)) (fun n f x => checkError M (m k) H (H-(n+1)) x ((T k).ucb (H-(n+1)) x) +
              ∑ y, M.pstar x ((T k).ucb (H-(n+1)) x) y * f y) n, fun _ => rfl, fun _ _ => rfl⟩
        have Rnn : ∀ n x, 0 ≤ Rr n x := by
          intro n; induction n with
          | zero => intro x; rw [Rr0]
          | succ n ih => intro x; rw [RrS]; exact add_nonneg (Cnn _ _ _)
                          (Finset.sum_nonneg (fun y _ => mul_nonneg ((hP _ _).1 y) (ih y)))
        have avg : ∀ x a (K c : ℝ) (R : X → ℝ), ∑ z, M.pstar x a z * (K * (R z + c)) =
            K * (∑ z, M.pstar x a z * R z + c) := by
          intro x a K c R
          have h1 := (hP x a).2
          calc _ = K * (∑ z, M.pstar x a z * R z) + K * c * ∑ z, M.pstar x a z := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro z _; ring
            _ = _ := by rw [h1]; ring
        obtain ⟨s, hs⟩ : ∃ s, s = gapMin M H / (32 * (H:ℝ)^2) := ⟨_, rfl⟩
        simp only [← hs] at Grec Drec hs0 clipb
        have GU : ∀ n ≤ H, ∀ y, (T k).Vbar H (H-n) y - (T k).Vlow H (H-n) y ≤
            (1 + 2/(H:ℝ))^n * (Rr n y + n * s) := by
          intro n; induction n with
          | zero => intro _ y; simp [QSupervisor.Vbar, QSupervisor.Vlow, Rr0]
          | succ n ih =>
            intro hn y
            have hτ : H - (n+1) < H := by omega
            have e : H - (n+1) + 1 = H - n := by omega
            have hG := Grec (H-(n+1)) hτ y
            rw [e] at hG
            set a := (T k).ucb (H-(n+1)) y
            have hPb : ∑ z, M.pstar y a z * ((T k).Vbar H (H-n) z - (T k).Vlow H (H-n) z) ≤
                (1 + 2/(H:ℝ))^n * (∑ z, M.pstar y a z * Rr n z + n * s) := by
              rw [← avg]; exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih (by omega) z) ((hP y a).1 z))
            rw [RrS]
            have hK := hc'p1 n
            have hc0 : (0:ℝ) ≤ 1 + 2/(H:ℝ) := by positivity
            have hCs : 0 ≤ checkError M (m k) H (H - (n + 1)) y a + s := add_nonneg (Cnn _ _ _) hs0
            have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc0 hK) hCs
            have h2 := mul_le_mul_of_nonneg_left hPb hc0
            have h3 : (1 + 2/(H:ℝ))^(n+1) * (checkError M (m k) H (H - (n + 1)) y a +
                ∑ z, M.pstar y a z * Rr n z + ((n+1 : ℕ) : ℝ) * s) =
                ((1 + 2/(H:ℝ))^n * (1 + 2/(H:ℝ))) * (checkError M (m k) H (H - (n + 1)) y a + s) +
                (1 + 2/(H:ℝ)) * ((1 + 2/(H:ℝ))^n * (∑ z, M.pstar y a z * Rr n z + n * s)) := by
              rw [pow_succ]; push_cast; ring
            rw [h3]
            have h4 : (1 + 2/(H:ℝ)) * (checkError M (m k) H (H - (n + 1)) y a + s +
                ∑ z, M.pstar y a z * ((T k).Vbar H (H-n) z - (T k).Vlow H (H-n) z)) =
                (1 + 2/(H:ℝ)) * (checkError M (m k) H (H - (n + 1)) y a + s) +
                (1 + 2/(H:ℝ)) * ∑ z, M.pstar y a z * ((T k).Vbar H (H-n) z - (T k).Vlow H (H-n) z) := by ring
            linarith
        have DU : ∀ n ≤ H, ∀ y, (T k).Vbar H (H-n) y - Vstar M H (H-n) y ≤
            (1 + 1/(H:ℝ))^n * (Rr n y + n * s) := by
          intro n; induction n with
          | zero => intro _ y; simp [QSupervisor.Vbar, VH, Rr0]
          | succ n ih =>
            intro hn y
            have hτ : H - (n+1) < H := by omega
            have e : H - (n+1) + 1 = H - n := by omega
            have hG := Drec (H-(n+1)) hτ y
            rw [e] at hG
            set a := (T k).ucb (H-(n+1)) y
            have hPb : ∑ z, M.pstar y a z * ((T k).Vbar H (H-n) z - Vstar M H (H-n) z) ≤
                (1 + 1/(H:ℝ))^n * (∑ z, M.pstar y a z * Rr n z + n * s) := by
              rw [← avg]; exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih (by omega) z) ((hP y a).1 z))
            rw [RrS]
            have hK := hcp1 (n+1)
            have hc0 : (0:ℝ) ≤ 1 + 1/(H:ℝ) := by positivity
            have hCs : 0 ≤ checkError M (m k) H (H - (n + 1)) y a + s := add_nonneg (Cnn _ _ _) hs0
            have h1 := le_mul_of_one_le_left hCs hK
            have h2 := mul_le_mul_of_nonneg_left hPb hc0
            have h3 : (1 + 1/(H:ℝ))^(n+1) * (checkError M (m k) H (H - (n + 1)) y a +
                ∑ z, M.pstar y a z * Rr n z + ((n+1 : ℕ) : ℝ) * s) =
                (1 + 1/(H:ℝ))^(n+1) * (checkError M (m k) H (H - (n + 1)) y a + s) +
                (1 + 1/(H:ℝ)) * ((1 + 1/(H:ℝ))^n * (∑ z, M.pstar y a z * Rr n z + n * s)) := by
              rw [pow_succ]; push_cast; ring
            rw [h3]
            linarith
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have dsucc' : ∀ (σ : DetPolicy X A) (t : ℕ) (y : X),
            occ M (t+1+1) σ (t+1) y (σ (t+1) y) = ∑ x, occ M (t+1) σ t x (σ t x) * M.pstar x (σ t x) y :=
          fun σ t y => dsucc σ t y
        have alg2 : ∀ (g C R P e s h : ℝ), 0 ≤ g → 0 ≤ C → 0 ≤ R → 0 ≤ P → 1 ≤ e → e ≤ 3 → 0 ≤ s →
            1 ≤ h → (0 < g → h * s ≤ g / 32) →
            g ≤ e^2 * (R + h*s) + (C + s + g / (32*h)) + 2 * (e * (P + h*s)) →
            g ≤ 3*C + 3*e^2*R + 6*e*P := by
          intro g C R P e s h hg hC hR hP he1 he3 hs h1 hgs hmain
          have hR2 := mul_nonneg (sq_nonneg e) hR
          have hP2 := mul_nonneg (show (0:ℝ) ≤ e by linarith) hP
          rcases hg.eq_or_lt with h0 | h0
          · rw [← h0]; linarith
          · have hhs := hgs h0
            have hs1 : s ≤ h * s := le_mul_of_one_le_left hs h1
            have hhs0 : 0 ≤ h * s := by positivity
            have he2 : e^2 * (h*s) ≤ 9 * (h*s) := mul_le_mul_of_nonneg_right (by nlinarith) hhs0
            have he1' : e * (h*s) ≤ 3 * (h*s) := mul_le_mul_of_nonneg_right he3 hhs0
            have hg32 : g / (32*h) ≤ g / 32 := by
              apply div_le_div_of_nonneg_left hg (by norm_num); linarith
            linarith
        have stepA : ∀ i, 0 < (π k).w i → ∀ t < H, ∀ x,
            stageGap M H t x ((π k).σ i t x) ≤ 3 * checkError M (m k) H t x ((π k).σ i t x) +
              3 * Real.exp 1 ^ 2 * Rr (H - t) x +
              6 * Real.exp 1 * ∑ y, M.pstar x ((π k).σ i t x) y * Rr (H - (t+1)) y := by
          intro i hi t ht x
          have hb := hsup i hi t ht x
          have h1 := gdec t ht x _ hb
          have h2 := Phi t ht x ((π k).σ i t x)
          have h3 := clipb t ht x ((π k).σ i t x)
          have hn1 : ((H-(t+1) : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
          have hn2 : ((H-t : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le _ _
          have hG : (T k).Vbar H t x - (T k).Vlow H t x ≤ Real.exp 1 ^ 2 * (Rr (H-t) x + H * s) := by
            have h4 := GU (H - t) (by omega) x
            rw [show H - (H - t) = t by omega] at h4
            have hp := hc'pow (H-t) (by omega)
            have h0 : 0 ≤ Rr (H-t) x + ((H-t : ℕ) : ℝ) * s := add_nonneg (Rnn _ _) (mul_nonneg (Nat.cast_nonneg _) hs0)
            have h5 : ((H-t : ℕ) : ℝ) * s ≤ H * s := mul_le_mul_of_nonneg_right hn2 hs0
            calc _ ≤ _ := h4
              _ ≤ Real.exp 1 ^ 2 * (Rr (H-t) x + ((H-t : ℕ) : ℝ) * s) := mul_le_mul_of_nonneg_right hp h0
              _ ≤ _ := by gcongr
          have hD : ∀ y, (T k).Vbar H (t+1) y - Vstar M H (t+1) y ≤ Real.exp 1 * (Rr (H-(t+1)) y + H * s) := by
            intro y
            have h4 := DU (H-(t+1)) (by omega) y
            rw [show H - (H - (t+1)) = t + 1 by omega] at h4
            have hp := hcpow (H-(t+1)) (by omega)
            have h0 : 0 ≤ Rr (H-(t+1)) y + ((H-(t+1) : ℕ) : ℝ) * s := add_nonneg (Rnn _ _) (mul_nonneg (Nat.cast_nonneg _) hs0)
            have h5 : ((H-(t+1) : ℕ) : ℝ) * s ≤ H * s := mul_le_mul_of_nonneg_right hn1 hs0
            calc _ ≤ _ := h4
              _ ≤ Real.exp 1 * (Rr (H-(t+1)) y + ((H-(t+1) : ℕ) : ℝ) * s) := mul_le_mul_of_nonneg_right hp h0
              _ ≤ _ := by gcongr
          set b := (π k).σ i t x with hbdef
          have hPD : ∑ y, M.pstar x b y * ((T k).Vbar H (t+1) y - Vstar M H (t+1) y) ≤
              Real.exp 1 * (∑ y, M.pstar x b y * Rr (H-(t+1)) y + H * s) := by
            rw [← avg]; exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hD y) ((hP x b).1 y))
          have hPD0 : 0 ≤ ∑ y, M.pstar x b y * ((T k).Vbar H (t+1) y - Vstar M H (t+1) y) :=
            Finset.sum_nonneg (fun y _ => mul_nonneg ((hP x b).1 y) (Dr (t+1) (by omega) y).1)
          have hc2 : 1 + 1/(H:ℝ) ≤ 2 := by
            have : 1/(H:ℝ) ≤ 1 := by rw [div_le_one hHpos]; exact_mod_cast hH
            linarith
          have h6 : (1 + 1/(H:ℝ)) * ∑ y, M.pstar x b y * ((T k).Vbar H (t+1) y - Vstar M H (t+1) y) ≤
              2 * (Real.exp 1 * (∑ y, M.pstar x b y * Rr (H-(t+1)) y + H * s)) :=
            (mul_le_mul_of_nonneg_right hc2 hPD0).trans (mul_le_mul_of_nonneg_left hPD (by norm_num))
          have hPR : 0 ≤ ∑ y, M.pstar x b y * Rr (H-(t+1)) y :=
            Finset.sum_nonneg (fun y _ => mul_nonneg ((hP x b).1 y) (Rnn _ y))
          have hgs : 0 < stageGap M H t x b → (H:ℝ) * s ≤ stageGap M H t x b / 32 := by
            intro hg
            have hm := gmin_le t ht x b hg
            rw [hs, show (H:ℝ) * (gapMin M H / (32 * (H:ℝ)^2)) = gapMin M H / 32 / H by field_simp]
            have := div_le_self (div_nonneg hgapMin (by norm_num : (0:ℝ) ≤ 32)) (show (1:ℝ) ≤ H by exact_mod_cast hH)
            linarith
          exact alg2 _ _ _ _ _ _ _ (gnn t ht x b) (Cnn _ _ _) (Rnn _ _) hPR he he3 hs0
            (by exact_mod_cast hH) hgs (by linarith)
        have RO : ∀ n τ, τ + n = H → ∀ σ' : DetPolicy X A, (∀ j x, τ ≤ j → σ' j x = (T k).ucb j x) →
            ∑ x, occ M (τ+1) σ' τ x (σ' τ x) * Rr n x =
              ∑ j ∈ Finset.Ico τ H, ∑ y, occ M (j+1) σ' j y (σ' j y) * checkError M (m k) H j y (σ' j y) := by
          intro n
          induction n with
          | zero => intro τ hτ σ' _; simp [Rr0, show τ = H by omega]
          | succ n ih =>
            intro τ hτ σ' hσ
            have e1 : H - (n+1) = τ := by omega
            have hrec := ih (τ+1) (by omega) σ' (fun j x hj => hσ j x (by omega))
            have hσ' : ∀ x, (T k).ucb τ x = σ' τ x := fun x => (hσ τ x le_rfl).symm
            rw [Finset.sum_eq_sum_Ico_succ_bot (show τ < H by omega), ← hrec]
            simp_rw [RrS, e1, hσ', mul_add, Finset.sum_add_distrib]
            congr 1
            simp_rw [dsucc', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
        have L1 : ∀ (σ : DetPolicy X A) j y, j < H →
            occ M (j+1) σ j y (σ j y) * checkError M (m k) H j y (σ j y) =
              ∑ a, occ M H σ j y a * checkError M (m k) H j y a := by
          intro σ j y hj
          rw [occH σ j y _ hj, Finset.sum_eq_single (σ j y)]
          · intro a _ ha; rw [occ_act σ H j y a, if_neg (Ne.symm ha), zero_mul]
          · simp
        have hE : 0 ≤ mixExpect M H (π k) (checkError M (m k) H) := mix_nonneg k _ Cnn
        have Znn : ∀ t y, 0 ≤ ∑ a, mixOcc M H (π k) t y a * checkError M (m k) H t y a := by
          intro t y; apply Finset.sum_nonneg; intro a _; apply mul_nonneg _ (Cnn _ _ _)
          unfold mixOcc; exact Finset.sum_nonneg (fun i _ => mul_nonneg ((hπ k).1 i) (occ_nn _ _ _ _ _))
        have EC : mixExpect M H (π k) (checkError M (m k) H) = ∑ t ∈ Finset.range H, ∑ y,
            ∑ a, mixOcc M H (π k) t y a * checkError M (m k) H t y a := by
          have hZ : ∀ t : Fin H, ∀ y, ∑ a, mixOcc M H (π k) t y a * checkError M (m k) H t y a =
              ∑ i, (π k).w i * (occ M (t+1) ((π k).σ i) t y ((π k).σ i t y) * checkError M (m k) H t y ((π k).σ i t y)) := by
            intro t y
            unfold mixOcc
            simp_rw [L1 _ t y t.isLt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
          rw [Finset.sum_range]; simp_rw [hZ]
          unfold mixExpect; simp_rw [F1, Finset.mul_sum]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_comm]
        have RtB : ∀ h ≤ H, ∑ i, (π k).w i * ∑ x, occ M (h+1) ((π k).σ i) h x ((π k).σ i h x) * Rr (H-h) x ≤
            ρ * mixExpect M H (π k) (checkError M (m k) H) := by
          intro h hh
          rcases Nat.lt_or_ge h H with hlt | hge
          · have step1 : ∀ i, ∑ x, occ M (h+1) ((π k).σ i) h x ((π k).σ i h x) * Rr (H-h) x =
                ∑ j ∈ Finset.Ico h H, ∑ y, ∑ a, occ M H (concat ((π k).σ i) h (T k).ucb) j y a *
                  checkError M (m k) H j y a := by
              intro i
              have hro := RO (H-h) h (by omega) (concat ((π k).σ i) h (T k).ucb)
                (fun j x hj => by unfold concat; rw [if_neg (by omega)])
              calc _ = ∑ x, occ M (h+1) (concat ((π k).σ i) h (T k).ucb) h x
                    (concat ((π k).σ i) h (T k).ucb h x) * Rr (H-h) x := by
                    apply Finset.sum_congr rfl; intro x _; rw [occ_concat _ _ h h x le_rfl]
                _ = _ := hro
                _ = _ := by
                    apply Finset.sum_congr rfl; intro j hj; apply Finset.sum_congr rfl; intro y _
                    exact L1 _ j y (Finset.mem_Ico.1 hj).2
            simp_rw [step1, Finset.mul_sum]
            have hvr' := hvr.2
            calc _ = ∑ j ∈ Finset.Ico h H, ∑ y, ∑ a, mixOcc M H (concatMix (π k) h (T k).ucb) j y a *
                    checkError M (m k) H j y a := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
                  unfold mixOcc concatMix; simp only [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro i _; ring
              _ ≤ ∑ j ∈ Finset.Ico h H, ∑ y, ρ * ∑ a, mixOcc M H (π k) j y a * checkError M (m k) H j y a := by
                  apply Finset.sum_le_sum; intro j hj; apply Finset.sum_le_sum; intro y _
                  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
                  have := hvr' h j y a (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
                  have := mul_le_mul_of_nonneg_right this (Cnn j y a)
                  linarith
              _ = ρ * ∑ j ∈ Finset.Ico h H, ∑ y, ∑ a, mixOcc M H (π k) j y a * checkError M (m k) H j y a := by
                  simp_rw [Finset.mul_sum]
              _ ≤ _ := by
                  rw [EC]; apply mul_le_mul_of_nonneg_left _ (by linarith)
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
                  · intro j _ _; exact Finset.sum_nonneg (fun y _ => Znn j y)
          · have : h = H := by omega
            subst this
            simp only [Nat.sub_self, Rr0, mul_zero, Finset.sum_const_zero]
            exact mul_nonneg (by linarith) hE
        have stepI : ∀ i, 0 < (π k).w i → Vstar0 M H - value M H ((π k).σ i) ≤
            3 * (∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) *
              checkError M (m k) H t x ((π k).σ i t x)) +
            ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x) +
              6 * Real.exp 1 * (∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x)) := by
          intro i hi
          have hpush : ∀ (t : ℕ) (R : X → ℝ), ∑ x, occ M (t+1) ((π k).σ i) t x ((π k).σ i t x) *
              ∑ y, M.pstar x ((π k).σ i t x) y * R y =
              ∑ y, occ M (t+1+1) ((π k).σ i) (t+1) y ((π k).σ i (t+1) y) * R y := by
            intro t R
            simp_rw [dsucc', Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
          rw [PDL, F1, Finset.mul_sum (s := Finset.univ), ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro t _
          rw [← hpush, Finset.mul_sum (s := Finset.univ), Finset.mul_sum (s := Finset.univ),
            Finset.mul_sum (s := Finset.univ), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro x _
          have hA := stepA i hi t t.isLt x
          have hD := occ_nn ((π k).σ i) ((t:ℕ)+1) t x ((π k).σ i t x)
          have := mul_le_mul_of_nonneg_left hA hD
          exact le_of_le_of_eq this (by ring)
        have hmix : Vstar0 M H - mixValue M H (π k) =
            ∑ i, (π k).w i * (Vstar0 M H - value M H ((π k).σ i)) := by
          unfold mixValue
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ k).2, one_mul]
        have hEdef : mixExpect M H (π k) (checkError M (m k) H) = ∑ i, (π k).w i *
            (∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) *
              checkError M (m k) H t x ((π k).σ i t x)) := by
          unfold mixExpect; simp_rw [F1]
        rw [hmix]
        have hw : ∀ i, (π k).w i * (Vstar0 M H - value M H ((π k).σ i)) ≤ (π k).w i * (3 *
            (∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) *
              checkError M (m k) H t x ((π k).σ i t x)) +
            ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x) +
              6 * Real.exp 1 * (∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x))) := by
          intro i
          rcases ((hπ k).1 i).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (stepI i h0) h0.le
        have hsplit : ∑ i, (π k).w i * (3 *
            (∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) *
              checkError M (m k) H t x ((π k).σ i t x)) +
            ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x) +
              6 * Real.exp 1 * (∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x))) =
            3 * mixExpect M H (π k) (checkError M (m k) H) +
            ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (∑ i, (π k).w i * ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x) +
              6 * Real.exp 1 * (∑ i, (π k).w i * ∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x)) := by
          have gen : ∀ (P Q : (π k).ι → Fin H → ℝ) (A : (π k).ι → ℝ) (α β : ℝ),
              ∑ i, (π k).w i * (3 * A i + ∑ t, (α * P i t + β * Q i t)) =
                3 * ∑ i, (π k).w i * A i + ∑ t, (α * ∑ i, (π k).w i * P i t + β * ∑ i, (π k).w i * Q i t) := by
            intro P Q A α β
            have e : ∀ i, (π k).w i * (3 * A i + ∑ t, (α * P i t + β * Q i t)) =
                3 * ((π k).w i * A i) + ∑ t, (α * ((π k).w i * P i t) + β * ((π k).w i * Q i t)) := by
              intro i; rw [mul_add, Finset.mul_sum]; congr 1
              · ring
              · apply Finset.sum_congr rfl; intro t _; ring
            simp only [e]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro t _
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hEdef]
          exact gen (fun i (t : Fin H) => ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x)
            (fun i (t : Fin H) => ∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x)
            (fun i => ∑ t : Fin H, ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) *
              checkError M (m k) H t x ((π k).σ i t x)) _ _
        have hlast : ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (∑ i, (π k).w i * ∑ x, occ M ((t:ℕ)+1) ((π k).σ i) t x ((π k).σ i t x) * Rr (H - t) x) +
              6 * Real.exp 1 * (∑ i, (π k).w i * ∑ x, occ M ((t:ℕ)+1+1) ((π k).σ i) ((t:ℕ)+1) x ((π k).σ i ((t:ℕ)+1) x) *
                Rr (H - ((t:ℕ)+1)) x)) ≤
            ∑ t : Fin H, (3 * Real.exp 1 ^ 2 * (ρ * mixExpect M H (π k) (checkError M (m k) H)) +
              6 * Real.exp 1 * (ρ * mixExpect M H (π k) (checkError M (m k) H))) := by
          apply Finset.sum_le_sum; intro t _
          have h1 := RtB t t.isLt.le
          have h2 := RtB ((t:ℕ)+1) (by have := t.isLt; omega)
          have he0 : (0:ℝ) ≤ Real.exp 1 := by linarith
          have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 3 * Real.exp 1 ^ 2 by positivity)
          have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 6 * Real.exp 1 by positivity)
          linarith
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlast
        have hfin := (Finset.sum_le_sum (fun i _ => hw i)).trans (le_of_eq hsplit)
        have hρE : 0 ≤ ρ * mixExpect M H (π k) (checkError M (m k) H) := mul_nonneg (by linarith) hE
        have hHρE : 0 ≤ (H:ℝ) * (ρ * mixExpect M H (π k) (checkError M (m k) H)) := mul_nonneg hHpos.le hρE
        have he2 : Real.exp 1 ^ 2 ≤ 3 * Real.exp 1 := by nlinarith
        have hk1 : (H:ℝ) * (3 * Real.exp 1 ^ 2 * (ρ * mixExpect M H (π k) (checkError M (m k) H)) +
              6 * Real.exp 1 * (ρ * mixExpect M H (π k) (checkError M (m k) H))) ≤
            40 * Real.exp 1 * H * ρ * mixExpect M H (π k) (checkError M (m k) H) := by
          have : (H:ℝ) * (3 * Real.exp 1 ^ 2 * (ρ * mixExpect M H (π k) (checkError M (m k) H)) +
              6 * Real.exp 1 * (ρ * mixExpect M H (π k) (checkError M (m k) H))) =
              (3 * Real.exp 1 ^ 2 + 6 * Real.exp 1) * ((H:ℝ) * (ρ * mixExpect M H (π k) (checkError M (m k) H))) := by ring
          rw [this]
          have h3 : 3 * Real.exp 1 ^ 2 + 6 * Real.exp 1 ≤ 40 * Real.exp 1 := by linarith
          calc _ ≤ 40 * Real.exp 1 * ((H:ℝ) * (ρ * mixExpect M H (π k) (checkError M (m k) H))) :=
                mul_le_mul_of_nonneg_right h3 hHρE
            _ = _ := by ring
        have : (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * mixExpect M H (π k) (checkError M (m k) H) =
            4 * mixExpect M H (π k) (checkError M (m k) H) +
              40 * Real.exp 1 * H * ρ * mixExpect M H (π k) (checkError M (m k) H) := by ring
        rw [this]
        linarith
      have hcore : loss ≤ (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * checkedSum := by
        show ∑ k, (Vstar0 M H - mixValue M H (π k)) ≤
          (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * ∑ k, mixExpect M H (π k) (checkError M (m k) H)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ => hep k)
      have h1 : loss ≤ (4 + 40 * Real.exp 1 * (H : ℝ) * ρ) * checkedSum +
          81 * (Real.exp 1) ^ 3 * (H : ℝ) * ρ * squaredSum := by
        have : 0 ≤ 81 * (Real.exp 1) ^ 3 * (H : ℝ) * ρ * squaredSum := by
          apply mul_nonneg _ hS; have : (0:ℝ) ≤ H * ρ := by linarith
          have : 0 ≤ Real.exp 1 ^ 3 := by positivity
          nlinarith
        linarith
      refine ⟨h1, ?_⟩
      have := mul_le_mul_of_nonneg_right hcoef hC
      nlinarith)
