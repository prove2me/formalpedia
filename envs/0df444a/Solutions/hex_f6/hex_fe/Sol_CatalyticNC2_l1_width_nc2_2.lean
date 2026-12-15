-- Prove2me | solution 2 for CatalyticNC2.l1_width_nc2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:18:44.855831+00:00
-- url     : https://prove2.me/submissions/8827b509-d51c-47f3-9685-76109a2b2293

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros
import Theorems.hex_5b.hex_c6.Thm_CatalyticLib_logProg_spec
import Theorems.hex_3d.hex_2e.Thm_CatalyticLib_mulProg_spec
import Theorems.hex_66.hex_70.Thm_CatalyticLib_logBudget_facts

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl
open CatalyticLib

namespace CatalyticNC2.LibWidthNc2

theorem pow_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧
    (n + 2) * (n + 2) < 2 ^ (2 * logBudget n) ∧ logBudget n ≤ n + 2 := by
  obtain ⟨h1, -, h3, -⟩ := logBudget_facts n
  refine ⟨h1, ?_, h3⟩
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' h1 h1

theorem encode_length_ge (I : Instance) (h : I.Valid) : 5 ≤ I.encode.length := by
  obtain ⟨ho, _⟩ := h
  simp only [Instance.encode, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

def prog1 : Prog 8 :=
  .seq (.op (.mov 1 0)) (.seq (.op (.dec 1)) (.seq (.op (.dec 1)) (.seq (logProg 1 2 6)
    (.seq (logProg 2 3 6) (.seq (logProg 0 4 6) (.seq (.op (.inc 4)) (mulProg 4 3 5 7)))))))

theorem main1 (x τ : List Bool) (hn : 5 ≤ x.length) :
    ∃ (sw : St 8) (tw : ℕ), Exec x (2 * logBudget x.length) prog1 (initSt x τ) sw tw ∧
      sw.cat = τ ∧ sw.out = [] ∧
      sw.reg 5 = logBudget x.length * Nat.log 2 (Nat.log 2 x.length) ∧
      tw ≤ x.length ^ 3 := by
  generalize hnd : x.length = n at hn ⊢
  generalize hwd : 2 * logBudget n = w
  obtain ⟨hp1, hp2, hp3⟩ := pow_facts n
  rw [hwd] at hp2
  have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  have hl1 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hl2 : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
  have hl3 : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 _
  generalize hs1 : Op.sem x w (.dec 1) (Op.sem x w (.dec 1) (Op.sem x w (.mov 1 0)
    (initSt x τ : St 8))) = s1
  have a0 : s1.reg 0 = n + 2 := by
    rw [← hs1]; simp [Op.sem, setReg, initSt, hnd]
  have a1 : s1.reg 1 = n := by
    rw [← hs1]; simp [Op.sem, setReg, initSt, hnd]
  have ac : s1.cat = τ := by rw [← hs1]; simp [Op.sem, setReg, initSt]
  have ao : s1.out = [] := by rw [← hs1]; simp [Op.sem, setReg, initSt]
  obtain ⟨s2, t2, he2, b2, f2, -, c2, o2, ht2⟩ :=
    logProg_spec (x := x) (w := w) 1 2 6 (by decide) s1 (by rw [a1]; nlinarith)
  rw [a1] at b2 ht2
  obtain ⟨s3, t3, he3, b3, f3, -, c3, o3, ht3⟩ :=
    logProg_spec (x := x) (w := w) 2 3 6 (by decide) s2 (by rw [b2]; nlinarith)
  rw [b2] at b3 ht3
  have a0' : s3.reg 0 = n + 2 := by
    rw [f3 0 (by decide) (by decide), f2 0 (by decide) (by decide), a0]
  obtain ⟨s4, t4, he4, b4, f4, -, c4, o4, ht4⟩ :=
    logProg_spec (x := x) (w := w) 0 4 6 (by decide) s3 (by rw [a0']; nlinarith)
  rw [a0'] at b4 ht4
  have b3' : s4.reg 3 = Nat.log 2 (Nat.log 2 n) := by
    rw [f4 3 (by decide) (by decide), b3]
  generalize hs5 : Op.sem x w (.inc 4) s4 = s5
  have hlb : (Nat.log 2 (n + 2) + 1) % 2 ^ w = logBudget n :=
    Nat.mod_eq_of_lt (by unfold logBudget at hp3; nlinarith)
  have d4 : s5.reg 4 = logBudget n := by
    rw [← hs5]; simp [Op.sem, setReg, b4, hlb]
  have d3 : s5.reg 3 = Nat.log 2 (Nat.log 2 n) := by
    rw [← hs5]; simp [Op.sem, setReg, b3']
  have dc : s5.cat = τ := by
    rw [← hs5]; simp [Op.sem, setReg, c4, c3, c2, ac]
  have dout : s5.out = [] := by
    rw [← hs5]; simp [Op.sem, setReg, o4, o3, o2, ao]
  obtain ⟨s6, t6, he6, b6, -, -, c6, o6, ht6⟩ :=
    mulProg_spec (x := x) (w := w) 4 3 5 7 (by decide) (by decide) (by decide) s5
      (by rw [d4, d3]; nlinarith)
  rw [d4, d3] at b6
  rw [d4] at ht6
  subst hs1 hs5
  refine ⟨s6, _, .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.seq he2 (.seq he3
    (.seq he4 (.seq (.op _ _) he6)))))), by rw [c6, dc], by rw [o6, dout], b6, ?_⟩
  have h25 : 5 * 5 * n ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) le_rfl
  have hcube : n ^ 3 = n * n * n := by ring
  omega

end CatalyticNC2.LibWidthNc2

theorem solution :
    ∃ (R c k : ℕ) (Wd : CatalyticMatching.Impl.Prog R) (ρ : Fin R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        ∀ τ : List Bool,
          ∃ (sw : CatalyticMatching.Impl.St R) (tw : ℕ),
            CatalyticMatching.Impl.Exec I.encode
              (c * CatalyticMatching.General.logBudget n) Wd
              (CatalyticMatching.Impl.initSt I.encode τ) sw tw ∧
            sw.cat = τ ∧ sw.out = [] ∧
            sw.reg ρ = CatalyticMatching.General.logBudget n * Nat.log 2 (Nat.log 2 n) ∧
            tw ≤ n ^ k := by
  refine ⟨8, 2, 3, CatalyticNC2.LibWidthNc2.prog1, 5, by norm_num, by norm_num, ?_⟩
  intro I hI
  dsimp only
  intro τ
  exact CatalyticNC2.LibWidthNc2.main1 I.encode τ
    (CatalyticNC2.LibWidthNc2.encode_length_ge I hI)

