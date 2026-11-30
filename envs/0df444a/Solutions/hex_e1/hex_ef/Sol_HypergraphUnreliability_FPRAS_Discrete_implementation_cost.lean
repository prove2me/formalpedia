-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.Discrete.implementation_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:02:47.114594+00:00
-- url     : https://prove2.me/submissions/636ec647-95e0-4aee-a241-034e8d0157dd

import Mathlib
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Theorems.hex_99.hex_38.Thm_HypergraphUnreliability_FPRAS_coin_bridge
import Theorems.hex_94.hex_0c.Thm_HypergraphUnreliability_FPRAS_Discrete_budget_polytime
import Theorems.hex_31.hex_fc.Thm_HypergraphUnreliability_FPRAS_Discrete_machineF_polytime
import Theorems.hex_94.hex_82.Thm_HypergraphUnreliability_FPRAS_Discrete_totalBits_poly
import Theorems.hex_f2.hex_1c.Thm_HypergraphUnreliability_FPRAS_RawInstance_encode_injective
import Theorems.hex_e1.hex_16.Thm_HypergraphUnreliability_FPRAS_Discrete_output_local
import Theorems.hex_93.hex_69.Thm_HypergraphUnreliability_FPRAS_Discrete_output_nonneg

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.ImplCost

open HypergraphUnreliability.FPRAS

lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma runsWithin_mono (M : CoinMachine) {w tape : List Bool} {B B' : ℕ} {out : List Bool}
    (h : M.RunsWithin w tape B out) (hB : B ≤ B') : M.RunsWithin w tape B' out := by
  obtain ⟨s, c, hs, hc, hl, ho, ht⟩ := h
  refine ⟨s, c, hs.trans hB, hc, hl, ho, fun s' hs' c' hc' => (ht s' hs' c' hc').trans ?_⟩
  omega

lemma doubledCode_append_inj : ∀ (w w' : List Bool) (c c' : List Bool),
    doubledCode w ++ false :: c = doubledCode w' ++ false :: c' → w = w' ∧ c = c'
  | [], [], c, c', h => by simpa [doubledCode] using h
  | [], b :: w', c, c', h => by simp [doubledCode] at h
  | b :: w, [], c, c', h => by simp [doubledCode] at h
  | b :: w, b' :: w', c, c', h => by
    simp only [doubledCode, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at h
    obtain ⟨hb, h⟩ := h
    have := doubledCode_append_inj w w' c c' (by simpa [doubledCode] using h)
    exact ⟨by rw [hb, this.1], this.2⟩

lemma bridgeInput_inj {w w' c c' : List Bool} (h : bridgeInput w c = bridgeInput w' c') :
    w = w' ∧ c = c' := by
  have := doubledCode_append_inj w w' c.reverse c'.reverse h
  exact ⟨this.1, List.reverse_injective this.2⟩

lemma bridgeBudget_encode (x : RawInstance) : Discrete.bridgeBudget x.encode = Discrete.totalBits x := by
  have h : ∃ y : RawInstance, y.encode = x.encode := ⟨x, rfl⟩
  unfold Discrete.bridgeBudget
  rw [dif_pos h]
  rw [RawInstance.encode_injective _ _ (Classical.choose_spec h)]

lemma machineF_eval (x : RawInstance) (coins : List Bool) (hc : coins.length = Discrete.totalBits x) :
    Discrete.machineF (bridgeInput x.encode coins) =
      fracCode (Discrete.outFrac (Discrete.output x (fun i => coins.getD i false))) := by
  have h : ∃ (y : RawInstance) (c : List Bool),
      c.length = Discrete.totalBits y ∧ bridgeInput x.encode coins = bridgeInput y.encode c :=
    ⟨x, coins, hc, rfl⟩
  unfold Discrete.machineF
  rw [dif_pos h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨h1, h2⟩ := bridgeInput_inj hs.2
  have hx := RawInstance.encode_injective _ _ h1
  rw [← h2, ← hx]

lemma outFrac_val {q : ℚ} (hq : 0 ≤ q) : (Discrete.outFrac q).val = q := by
  unfold Discrete.outFrac Frac.val
  simp only
  have : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    exact_mod_cast this
  rw [this]
  exact Rat.num_div_den q

end HypergraphUnreliability.FPRAS.ImplCost

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.ImplCost in
theorem solution :
    ∃ (M : CoinMachine) (P : Polynomial ℕ), ∀ x : RawInstance, x.Valid →
      Discrete.totalBits x ≤ P.eval x.resourceSize ∧
      ∀ (T : ℕ), P.eval x.resourceSize < T → ∀ ω : Fin T → Bool,
        ∃ û : Frac, 0 < û.den ∧ û.val = Discrete.output x (tapeBit ω) ∧
          M.RunsWithin x.encode (tapeList ω) (P.eval x.resourceSize) (fracCode û) := by
  obtain ⟨M, p, hM⟩ := coin_bridge Discrete.bridgeBudget Discrete.machineF
    Discrete.budget_polytime Discrete.machineF_polytime
  obtain ⟨Q, hQ⟩ := Discrete.totalBits_poly
  refine ⟨M, p.comp (Polynomial.X + Q) + Q, fun x hx => ?_⟩
  have hencle : x.encode.length ≤ x.resourceSize := by
    unfold RawInstance.resourceSize; omega
  have htb : Discrete.totalBits x ≤ Q.eval x.resourceSize := hQ x hx
  have hP : ∀ s, (p.comp (Polynomial.X + Q) + Q).eval s = p.eval (s + Q.eval s) + Q.eval s := by
    intro s; simp
  refine ⟨by rw [hP]; omega, fun T hT ω => ?_⟩
  rw [hP] at hT
  have hB := bridgeBudget_encode x
  have hlen : (tapeList ω).length = T := by simp [tapeList]
  have hle : Discrete.bridgeBudget x.encode ≤ (tapeList ω).length := by rw [hB, hlen]; omega
  have hrun := hM x.encode (tapeList ω) hle
  rw [hB] at hrun
  have hcl : ((tapeList ω).take (Discrete.totalBits x)).length = Discrete.totalBits x := by
    rw [List.length_take, hlen]; omega
  rw [machineF_eval x _ hcl] at hrun
  have hloc : Discrete.output x (fun i => ((tapeList ω).take (Discrete.totalBits x)).getD i false) =
      Discrete.output x (tapeBit ω) := by
    apply Discrete.output_local
    intro i hi
    have hiT : i < T := by omega
    simp [List.getD_eq_getElem?_getD, hi, tapeList, tapeBit, hiT]
  rw [hloc] at hrun
  refine ⟨Discrete.outFrac (Discrete.output x (tapeBit ω)), ?_, ?_, ?_⟩
  · simp [Discrete.outFrac, Rat.den_pos]
  · exact outFrac_val (Discrete.output_nonneg x _)
  · apply runsWithin_mono M hrun
    rw [hP]
    have := poly_eval_mono p (show x.encode.length + Discrete.totalBits x ≤
      x.resourceSize + Q.eval x.resourceSize by omega)
    omega
