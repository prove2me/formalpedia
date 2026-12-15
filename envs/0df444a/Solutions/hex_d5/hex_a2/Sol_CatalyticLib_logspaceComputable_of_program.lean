-- Prove2me | solution 1 for CatalyticLib.logspaceComputable_of_program
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:03.926508+00:00
-- url     : https://prove2.me/submissions/135d8367-5de9-4dcb-bf7d-79fe532b69f3

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
import Definitions.hex_4d.hex_86.Def_CMatch_COMP

open CatalyticMatching.General CatalyticMatching.Impl

namespace LcOfProg

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- Every op preserves the length of the catalytic tape. -/
theorem exec_cat_length {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    s'.cat.length = s.cat.length := by
  induction h with
  | skip => rfl
  | op o s => cases o <;> simp [Op.sem, setReg]
  | seq _ _ ih₁ ih₂ => omega
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ => omega

theorem logBudget_succ_le (n : ℕ) : logBudget n + 1 ≤ (n + 2) ^ 2 := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  nlinarith

theorem time_le (n A q t t' : ℕ) (ht : t ≤ (n + 2) ^ q)
    (ht' : t' ≤ A * (logBudget n + 1) * (t + n + 2)) : t' ≤ (n + 2) ^ (A + q + 4) := by
  have hA : A ≤ (n + 2) ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
    omega
  have hlb := logBudget_succ_le n
  have hq1 : 1 ≤ (n + 2) ^ q := Nat.one_le_pow _ _ (by omega)
  have h3 : t + n + 2 ≤ (n + 2) ^ q * (n + 2) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (n ^ 2 + 4 * n + 3) hq1]
  calc t' ≤ A * (logBudget n + 1) * (t + n + 2) := ht'
    _ ≤ (n + 2) ^ A * (n + 2) ^ 2 * ((n + 2) ^ q * (n + 2) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hlb) h3
    _ = (n + 2) ^ (A + q + 4) := by ring

end LcOfProg

open LcOfProg in
theorem solution (f : List Bool → List Bool) (R c q : ℕ)
    (hR : 1 ≤ R) (hc : 1 ≤ c) (P : CatalyticMatching.Impl.Prog R)
    (h : ∀ x : List Bool, ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
      CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget x.length) P
        (CatalyticMatching.Impl.initSt x []) s' t ∧
      s'.out = f x ∧ t ≤ (x.length + 2) ^ q) :
    CatalyticLib.LogspaceComputable f := by
  obtain ⟨M, A, B, hM⟩ := CatalyticMatching.Impl.compileCorrect R c hR hc P
  refine ⟨M, A + B + q + 4, ?_⟩
  intro x
  obtain ⟨s', t, hE, hout, ht⟩ := h x
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ := hM x [] s' t hE
  have hcat : s'.cat = [] := by
    apply List.eq_nil_of_length_eq_zero
    have hl := exec_cat_length hE
    simpa [CatalyticMatching.Impl.initSt] using hl
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · exact (time_le _ A q t t' ht ht').trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb s hs cf hcf) (Nat.mul_le_mul_right _ (by omega))

-- end
