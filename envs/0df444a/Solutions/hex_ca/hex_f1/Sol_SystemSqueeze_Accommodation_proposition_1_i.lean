-- Prove2me | solution 1 for SystemSqueeze.Accommodation.proposition_1_i
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:43:50.23652+00:00
-- url     : https://prove2.me/submissions/12fe0cfa-b06b-455f-8197-c767d3a7ae54

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_f3.hex_76.Thm_SystemSqueeze_Accommodation_accommodation_equilibrium
import Theorems.hex_b8.hex_14.Thm_SystemSqueeze_Accommodation_escalation_equilibrium
import Theorems.hex_96.hex_00.Thm_SystemSqueeze_Accommodation_no_entry_equilibrium

namespace SystemSqueeze.Accommodation

/-- Proposition 1 (i), p. 16, with its proof, pp. 33–34. With `K̄` the value of `K` at which
`A`'s entry benefit (2) vanishes and `K̲` the value at which `B`'s entry benefit (3) vanishes:
`0 < K̲ < K̄`; `A` enters (given `B` stays out) iff `K ≤ K̄`; `B` enters (given `A` is in) iff
`K ≤ K̲`; accommodation occurs iff `K̲ < K ≤ K̄` (the printed interval `[K̄, K̲)` is a slip, the
proof has `K̲ < K ≤ K̄`); escalation occurs iff `K ≤ K̲`. -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ)
    (n : NoEntryPrices) (a : AccPrices) (e : EscPrices)
    (hn : IsNoEntryEq UC n) (ha : IsAccEq UC UI γ a) (he : IsEscEq UC UI γ e)
    (Kbar Kund : ℝ) (hKbar : Kbar = benefitA UC UI γ n a 0)
    (hKund : Kund = benefitB UC UI γ a e 0) :
    0 < Kund ∧ Kund < Kbar ∧
    ∀ K : ℝ, 0 ≤ K →
      (0 ≤ benefitA UC UI γ n a K ↔ K ≤ Kbar) ∧
      (0 ≤ benefitB UC UI γ a e K ↔ K ≤ Kund) ∧
      (AccommodationOutcome UC UI γ n a e K ↔ Kund < K ∧ K ≤ Kbar) ∧
      (EscalationOutcome UC UI γ a e K ↔ K ≤ Kund) := by
  classical
  have hp := h.2.1
  have hg := h.2.2.1
  have hlt := h.2.2.2.1
  have ha1 : 0 < 1+γ := by linarith
  have ha2 : 0 < 1-γ := by linarith
  have ha3 : 0 < 1+2*γ := by linarith
  have ha4 : 0 < 2-γ := by linarith
  let D := 36*(1+γ)*(1-γ)*(1+2*γ)*(2-γ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have p0 := ((no_entry_equilibrium UC h.1 n).2 hn)
  have p1 := ((accommodation_equilibrium UC UI γ h a).2 ha)
  have p2 := ((escalation_equilibrium UC UI γ h e).2 he)
  have pp : profitA2 UC UI γ e = profitB2 UC UI γ e := p2.1.trans p2.2.symm
  have ka : Kbar = profitA1 UC UI γ a - profitA0 UC n := by
    simpa [benefitA] using hKbar
  have kb : Kund = profitB2 UC UI γ e - profitB1 UC UI γ a := by
    simpa [benefitB] using hKund
  have e1 : Kund*D =
      4*(2-γ)^2*(γ*UC-UI)^2 +
        (1-γ)^2*(20+56*γ+γ^2*(28-8*γ))*UI^2 := by
    rw [kb,p2.2,p1.2]
    dsimp [D]
    field_simp [ha1.ne',ha2.ne',ha3.ne',ha4.ne'] <;> ring
  have e2 : (Kbar-Kund)*D =
      8*γ*(2-γ)^2*(γ*UC-UI)^2 +
        γ*(1-γ)*(4+13*γ+11*γ^2+2*γ^3)*UI^2 := by
    rw [ka,kb,p1.1,p1.2,p2.2,p0.1]
    dsimp [D]
    field_simp [ha1.ne',ha2.ne',ha3.ne',ha4.ne'] <;> ring
  have hu : 0 < Kund := by
    have hh : 0 < 28-8*γ := by linarith
    have H : 0 < Kund*D := by rw [e1]; positivity
    by_contra! hK
    exact H.not_ge (mul_nonpos_of_nonpos_of_nonneg hK hD.le)
  have hb : Kund < Kbar := by
    have H : 0 < (Kbar-Kund)*D := by rw [e2]; positivity
    by_contra! hK
    exact H.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hK) hD.le)
  refine ⟨hu,hb,?_⟩
  intro K hK
  have ba : benefitA UC UI γ n a K = Kbar-K := by rw [ka]; simp [benefitA]; ring
  have bb : benefitB UC UI γ a e K = Kund-K := by rw [kb]; simp [benefitB]; ring
  refine ⟨by rw [ba]; exact sub_nonneg,by rw [bb]; exact sub_nonneg,?_,?_⟩
  · rw [AccommodationOutcome,ba,bb,sub_nonneg,sub_neg]
    exact and_comm
  · rw [EscalationOutcome,pp]
    change (0 ≤ benefitB UC UI γ a e K ∧ 0 ≤ benefitB UC UI γ a e K) ↔ _
    rw [bb,sub_nonneg,and_self]


end SystemSqueeze.Accommodation
