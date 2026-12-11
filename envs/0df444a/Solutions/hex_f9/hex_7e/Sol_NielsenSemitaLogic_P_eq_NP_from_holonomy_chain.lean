-- Prove2me | solution 1 for NielsenSemitaLogic.P_eq_NP_from_holonomy_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:26:43.873304+00:00
-- url     : https://prove2.me/submissions/c137caab-ac30-4034-b7f3-b04132c831ad

import Mathlib
import Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF
import Definitions.hex_1c.hex_32.Def_NS_Complexity
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_04.hex_d8.Def_NS_Charge
import Definitions.hex_eb.hex_01.Def_NS_Niven
open NielsenSemitaLogic
theorem solution
    (h_cl : SAT3Language ∈ ClassP StandardTMModel → PEqNP StandardTMModel)
    (L : LevinCover {φ : Formula3CNF // IsSatisfiable φ})
    (h_br : UniformCollapse L → SAT3Language ∈ ClassP StandardTMModel)
    (E : SATEncoding L) (C : CompactClosure E)
    (H : HopfCharge E) (S : ContractionSpectrum E H)
    (holonomy_angle : E.Space → ℝ)
    (holonomy_rational : ∀ x ∈ C.F, (∀ φ, E.encode φ ≠ x) →
      ∃ r : ℚ, Real.cos (holonomy_angle x) = (r : ℝ))
    (holonomy_non_niven : ∀ x ∈ C.F, (∀ φ, E.encode φ ≠ x) →
      Real.cos (holonomy_angle x) ∉ ({0, 1/2, -1/2, 1, -1} : Set ℝ))
    (eigMod_from_holonomy : ∀ x ∈ C.F, (∀ φ, E.encode φ ≠ x) →
      NoPeriodicModes (holonomy_angle x) → S.eigMod x = 0) :
    PEqNP StandardTMModel := by
  let _ := E.top
  have haar : ∀ x ∈ C.F, (∀ φ, E.encode φ ≠ x) → S.eigMod x < 1 := by
    intro x hx hne
    have hnp : NoPeriodicModes (holonomy_angle x) := by
      intro q hq n hqn
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hα : holonomy_angle x = ((2 * n / q : ℚ) : ℝ) * Real.pi := by
        push_cast
        field_simp
        linarith
      have hn := niven ⟨(2 * n / q : ℚ), hα⟩ (holonomy_rational x hx hne)
      apply holonomy_non_niven x hx hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢
      rcases hn with h | h | h | h | h <;> simp [h]
    rw [eigMod_from_holonomy x hx hne hnp]; norm_num
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have hcov : CoversClosure E C := by
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.2 ⟨k, (E.encode_respects k φ).1 hk⟩
    · push Not at hx2
      have h := haar x hx hx2
      have hpos : 0 < 1 - S.eigMod x := by linarith
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.2 ⟨q, H.charge_in_stage x q
        (S.contraction_gives_charge x q (by linarith))⟩
  obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
    (fun k => E.openStage_isOpen k) hcov hmono.directed_le
  exact h_cl (h_br ⟨K, fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))⟩)
