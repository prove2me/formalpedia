-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_ejr_plus_k_log_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:03:25.63765+00:00
-- url     : https://prove2.me/submissions/8548a69d-e16e-4340-bc8b-a966611daa1e

import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.T3Log

open MixedPB

/-- Peeling lemma: if every nonempty subgroup `S` contains a member with
`|S| L ≤ A + |S| ℓ_i`, then `∑_{j=1}^{|N|} max(0, L - A/j) ≤ ∑_{i∈N} ℓ_i`. -/
theorem subset_sum_bound {ι : Type*} [DecidableEq ι] (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (L A : ℝ) : ∀ (m : ℕ) (N : Finset ι), N.card = m →
      (∀ S ⊆ N, S.Nonempty → ∃ i ∈ S, (S.card : ℝ) * L ≤ A + (S.card : ℝ) * ℓ i) →
      ∑ j ∈ Finset.range m, max 0 (L - A / ((j : ℝ) + 1)) ≤ ∑ i ∈ N, ℓ i := by
  intro m
  induction m with
  | zero =>
      intro N _ _
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => hℓ i
  | succ m ih =>
      intro N hN hP
      have hne : N.Nonempty := by rw [← Finset.card_pos, hN]; omega
      obtain ⟨i0, hi0, hle⟩ := hP N subset_rfl hne
      rw [hN] at hle
      have hcard : (N.erase i0).card = m := by rw [Finset.card_erase_of_mem hi0, hN]; rfl
      have hP' : ∀ S ⊆ N.erase i0, S.Nonempty →
          ∃ i ∈ S, (S.card : ℝ) * L ≤ A + (S.card : ℝ) * ℓ i :=
        fun S hS hSne => hP S (hS.trans (Finset.erase_subset _ _)) hSne
      have h1 := ih (N.erase i0) hcard hP'
      rw [Finset.sum_range_succ, ← Finset.add_sum_erase N ℓ hi0]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : max 0 (L - A / ((m : ℝ) + 1)) ≤ ℓ i0 := by
        refine max_le (hℓ i0) ?_
        push_cast at hle
        rw [sub_le_iff_le_add,
          show ℓ i0 + A / ((m : ℝ) + 1) = (A + ((m : ℝ) + 1) * ℓ i0) / ((m : ℝ) + 1) by
            field_simp; ring,
          le_div_iff₀ hm1]
        linarith
      linarith

/-- The continuous comparison function `G(x) = x - A - A log(x/A)` for `x ≥ A`, else `0`. -/
noncomputable def Gp (A x : ℝ) : ℝ := if A ≤ x then x - A - A * Real.log (x / A) else 0

theorem sum_nonneg_max (A : ℝ) (g : ℕ) :
    0 ≤ ∑ j ∈ Finset.range g, max 0 (1 - A / ((j : ℝ) + 1)) :=
  Finset.sum_nonneg fun j _ => le_max_left _ _

/-- Discrete-versus-continuous comparison:
`∑_{j=1}^{g} max(0, 1 - A/j) ≥ g - A - A log(g/A)` whenever `A ≤ g`. -/
theorem harm (A : ℝ) (hA : 0 < A) :
    ∀ g : ℕ, Gp A g ≤ ∑ j ∈ Finset.range g, max 0 (1 - A / ((j : ℝ) + 1)) := by
  intro g
  induction g with
  | zero =>
      simp only [Gp, Nat.cast_zero, Finset.range_zero, Finset.sum_empty]
      rw [if_neg (not_le.2 hA)]
  | succ g ih =>
      rw [Finset.sum_range_succ]
      have hS0 := sum_nonneg_max A g
      set x : ℝ := (g : ℝ) + 1 with hxdef
      have hxc : ((g + 1 : ℕ) : ℝ) = x := by push_cast; rfl
      rw [hxc]
      have hx0 : 0 < x := by positivity
      by_cases hx : A ≤ x
      · unfold Gp; rw [if_pos hx]
        have hterm : 1 - A / x ≤ max 0 (1 - A / x) := le_max_right _ _
        by_cases hg : A ≤ (g : ℝ)
        · unfold Gp at ih; rw [if_pos hg] at ih
          have hg0 : (0 : ℝ) < g := lt_of_lt_of_le hA hg
          have hlog : 1 - (x / g)⁻¹ ≤ Real.log (x / g) :=
            Real.one_sub_inv_le_log_of_pos (div_pos hx0 hg0)
          rw [inv_div, Real.log_div hx0.ne' hg0.ne'] at hlog
          rw [Real.log_div hx0.ne' hA.ne'] 
          rw [Real.log_div hg0.ne' hA.ne'] at ih
          have hgx : 1 - (g : ℝ) / x = 1 / x := by
            rw [eq_div_iff hx0.ne', sub_mul, div_mul_cancel₀ _ hx0.ne', hxdef]; ring
          rw [hgx] at hlog
          have hAx : A / x ≤ A * (Real.log x - Real.log g) := by
            have := mul_le_mul_of_nonneg_left hlog hA.le
            rwa [mul_one_div] at this
          nlinarith
        · push_neg at hg
          have hlog : 1 - (x / A)⁻¹ ≤ Real.log (x / A) :=
            Real.one_sub_inv_le_log_of_pos (div_pos hx0 hA)
          rw [inv_div] at hlog
          have hxA1 : x - A ≤ 1 := by rw [hxdef]; linarith
          have key : x - A - A * Real.log (x / A) ≤ 1 - A / x := by
            have h1 : x - A - A * Real.log (x / A) ≤ x - A - A * (1 - A / x) := by
              nlinarith
            have h2 : x - A - A * (1 - A / x) ≤ 1 - A / x := by
              rw [show x - A - A * (1 - A / x) = (x - A) * (x - A) / x by field_simp <;> ring_nf,
                show 1 - A / x = (x - A) / x by field_simp]
              apply div_le_div_of_nonneg_right _ hx0.le
              nlinarith
            linarith
          linarith
      · unfold Gp; rw [if_neg hx]
        have := le_max_left 0 (1 - A / x)
        linarith

theorem vs_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (i : Fin n) (S : Finset P) :
    voterSatisfaction I I.cost i S = costSatisfaction I i S := by
  unfold voterSatisfaction costSatisfaction costSet
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Low-support Equal-Split payment of voter `i`, relative to project `p`. -/
noncomputable def low (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) : ℝ :=
  ∑ q ∈ (pre.filter fun q => (supporters I q).card < (supporters I p).card) ∩ I.approvals i,
    I.cost q / ((supporters I q).card : ℝ)

theorem low_nonneg (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) :
    0 ≤ low I pre p i :=
  Finset.sum_nonneg fun q _ => div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

theorem pay_bound (I : Instance n P) (pre : Finset P) (p : P) (i : Fin n) (g : ℕ)
    (hg : g ≤ (supporters I p).card) :
    (g : ℝ) * equalSplitPayment I pre i ≤
      costSet I (pre ∩ I.approvals i) + (g : ℝ) * low I pre p i := by
  have hlow : low I pre p i = ∑ q ∈ pre ∩ I.approvals i,
      (if (supporters I q).card < (supporters I p).card then
        I.cost q / ((supporters I q).card : ℝ) else 0) := by
    unfold low
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hlow]
  unfold equalSplitPayment costSet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hc := (I.cost_pos q).le
  set m := (supporters I q).card with hm
  by_cases hlt : m < (supporters I p).card
  · rw [if_pos hlt]; linarith
  · rw [if_neg hlt, mul_zero, add_zero]
    have hgm : g ≤ m := by omega
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have : g = 0 := by omega
      subst this; simp [hc]
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hpos
      have hgm' : (g : ℝ) ≤ m := by exact_mod_cast hgm
      rw [mul_div_assoc', div_le_iff₀ hmpos]
      nlinarith

end MixedPB.T3Log

open MixedPB MixedPB.T3Log in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC : ∀ u : ℝ, 0 < u → (k : ℝ) * u ≤ γ →
      u ≤ 1 - (γ - ((k : ℝ) - 1) * u) +
        (γ - ((k : ℝ) - 1) * u) * Real.log (γ - ((k : ℝ) - 1) * u)) :
    EJRPlusK I (αE * γ) k Pstar := by
  obtain ⟨L, ⟨hL1, ⟨j, hj⟩⟩, hαE⟩ := hmin
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ0 : ∀ i, 0 ≤ π i := hprofile.2.1.1
  have hL0 : 0 ≤ L := by rw [← hj]; linarith [hb0 j, hπ0 j]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro N' hne Q hQ hQc
  have hQne : Q.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨x, hxQ, hxmin⟩ := Finset.exists_min_image Q I.cost hQne
  have hx := hQ hxQ
  have hcQ : (k : ℝ) * I.cost x ≤ costSet I Q := by
    have := Finset.card_nsmul_le_sum Q I.cost (I.cost x) hxmin
    rw [hQc, nsmul_eq_mul] at this
    exact this
  have hcx := I.cost_pos x
  set g := N'.card with hg
  have hgpos : 0 < g := Finset.card_pos.2 hne
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hthr : αE * γ * (g : ℝ) * I.budget / (n : ℝ) = γ * ((g : ℝ) * L) := by
    rw [hαE]; field_simp
  rw [hthr]
  by_contra hcon
  push_neg at hcon
  have hsat0 : ∀ m, 0 ≤ costSatisfaction I m Pstar :=
    fun m => Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  obtain ⟨m0, hm0⟩ := hne
  have hc0 := hcon m0 hm0
  have hkc : (k : ℝ) * I.cost x ≤ γ * ((g : ℝ) * L) := by linarith [hsat0 m0]
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hkc; simp at hkc; nlinarith
  -- membership facts
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter] at hx
  have hN'p : N' ⊆ supporters I x := fun i hi => by
    simp [supporters]; exact hx.1.2 i hi
  have hgp : N'.card ≤ (supporters I x).card := Finset.card_le_card hN'p
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  have hmono : ∀ s t : MESState n P, MESRun I I.cost s t → s.chosen ⊆ t.chosen := by
    intro s t hst
    induction hst with
    | refl s => exact le_rfl
    | step s t u q ρ _ ht _ ih =>
      subst ht; exact (Finset.subset_insert _ _).trans ih
  have hxpre : x ∉ pre := fun hpre => hx.2 (by rw [← hch]; exact hmono _ _ hrun hpre)
  have hlow : ∑ i, low I pre x i < I.cost x := by
    have := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
      (by simp [costSet]; exact hBG) x hxpre
    simpa [low] using this
  set A : ℝ := γ * ((g : ℝ) * L) - ((k : ℝ) - 1) * I.cost x with hAdef
  have hAc : I.cost x ≤ A := by rw [hAdef]; nlinarith
  -- subgroup property
  have hprop : ∀ S ⊆ N', S.Nonempty →
      ∃ i ∈ S, (S.card : ℝ) * L ≤ A + (S.card : ℝ) * low I pre x i := by
    intro S hSN' hSne
    by_contra hS
    push_neg at hS
    apply mes_ejr_plus_core_individual I pre b hb0 u hrun hterm x (by rw [hch]; exact hx.2)
      S hSne (hSN'.trans hN'p)
    intro i hi
    have hiN' := hSN' hi
    have hSi := hS i hi
    rw [vs_eq, vs_eq, hch]
    have hpb := pay_bound I pre x i g hgp
    have hπi : π i = equalSplitPayment I pre i := by rw [hequal]
    rw [← hπi] at hpb
    have hsat : costSet I (pre ∩ I.approvals i) = costSatisfaction I i pre := rfl
    rw [hsat] at hpb
    have hc := hcon i hiN'
    have hLi := hL1 i
    have hScard : (S.card : ℝ) ≤ g := by exact_mod_cast Finset.card_le_card hSN'
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hSne
    have hπ := hπ0 i
    have hlo := low_nonneg I pre x i
    have he0 : 0 ≤ costSatisfaction I i pre :=
      Finset.sum_nonneg fun q _ => (I.cost_pos q).le
    -- |S| π_i ≤ e_i + |S| ℓ_i
    have hSπ : (S.card : ℝ) * π i ≤ costSatisfaction I i pre + (S.card : ℝ) * low I pre x i := by
      have h1 : (S.card : ℝ) * ((g : ℝ) * π i) ≤
          (S.card : ℝ) * (costSatisfaction I i pre + (g : ℝ) * low I pre x i) :=
        mul_le_mul_of_nonneg_left hpb hSpos.le
      have h2 : (S.card : ℝ) * costSatisfaction I i pre ≤ (g : ℝ) * costSatisfaction I i pre :=
        mul_le_mul_of_nonneg_right hScard he0
      have h3 : (g : ℝ) * ((S.card : ℝ) * π i) ≤
          (g : ℝ) * (costSatisfaction I i pre + (S.card : ℝ) * low I pre x i) := by nlinarith
      exact le_of_mul_le_mul_left h3 hgR
    have hSb : (S.card : ℝ) * L ≤ (S.card : ℝ) * π i + (S.card : ℝ) * b i := by
      have := mul_le_mul_of_nonneg_left hLi hSpos.le
      linarith
    nlinarith
  -- peeling + comparison
  have hpeel := subset_sum_bound (low I pre x) (low_nonneg I pre x) L A g N' rfl hprop
  have hsub : ∑ i ∈ N', low I pre x i ≤ ∑ i, low I pre x i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => low_nonneg I pre x i)
  set AL : ℝ := A / L with hALdef
  have hAL0 : 0 < AL := div_pos (lt_of_lt_of_le hcx hAc) hLpos
  have hscale : ∑ j ∈ Finset.range g, max 0 (L - A / ((j : ℝ) + 1)) =
      L * ∑ j ∈ Finset.range g, max 0 (1 - AL / ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_max_of_nonneg _ _ hLpos.le, mul_zero]
    congr 1
    rw [hALdef]; field_simp
  have hharm := harm AL hAL0 g
  have hALg : AL ≤ g := by
    rw [hALdef, div_le_iff₀ hLpos, hAdef]
    have : 0 ≤ ((k : ℝ) - 1) * I.cost x := mul_nonneg (by linarith) hcx.le
    nlinarith
  unfold Gp at hharm
  rw [if_pos hALg] at hharm
  -- apply the analytic condition with u = c / (g L)
  set uu : ℝ := I.cost x / ((g : ℝ) * L) with huu
  have hgL : 0 < (g : ℝ) * L := mul_pos hgR hLpos
  have hu0 : 0 < uu := div_pos hcx hgL
  have hku : (k : ℝ) * uu ≤ γ := by
    rw [huu, ← mul_div_assoc, div_le_iff₀ hgL]; linarith
  have ha : γ - ((k : ℝ) - 1) * uu = AL / g := by
    rw [huu, hALdef, hAdef]; field_simp <;> ring_nf
  have hCu := hC uu hu0 hku
  rw [ha] at hCu
  have hlogeq : Real.log ((g : ℝ) / AL) = - Real.log (AL / g) := by
    rw [← Real.log_inv, inv_div]
  have key : I.cost x ≤ L * ((g : ℝ) - AL - AL * Real.log ((g : ℝ) / AL)) := by
    rw [hlogeq]
    have e1 : L * ((g : ℝ) - AL - AL * -Real.log (AL / g)) =
        ((g : ℝ) * L) * (1 - AL / g + AL / g * Real.log (AL / g)) := by
      field_simp <;> ring_nf
    rw [e1]
    have e2 : I.cost x = ((g : ℝ) * L) * uu := by rw [huu]; field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left hCu hgL.le
  have h1 : L * ((g : ℝ) - AL - AL * Real.log ((g : ℝ) / AL)) ≤
      ∑ j ∈ Finset.range g, max 0 (L - A / ((j : ℝ) + 1)) := by
    rw [hscale]; exact mul_le_mul_of_nonneg_left hharm hLpos.le
  linarith
