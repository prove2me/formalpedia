-- Prove2me | solution 1 for CatalyticNC2.l1_width_nc2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:56:31.316268+00:00
-- url     : https://prove2.me/submissions/5e7e39b5-e457-40c2-aa2e-2443a9e3aa85

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolWidthNc2

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- `dst := Nat.log 2 src`, clobbering `tmp`. -/
def logProg (src dst tmp : Fin R) : Prog R :=
  .seq (.op (.mov tmp src)) (.seq (.op (.shr tmp)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero tmp)) (.seq (.op (.inc dst)) (.op (.shr tmp))))))

theorem logProg_spec (src dst tmp : Fin R) (hdt : dst ≠ tmp) (s : St R)
    (hv : s.reg src < 2 ^ w) :
    ∃ s' t, Exec x w (logProg src dst tmp) s s' t ∧ s'.reg dst = Nat.log 2 (s.reg src) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * Nat.log 2 (s.reg src) + 6 := by
  generalize hvdef : s.reg src = v at hv ⊢
  have hlv : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero tmp))
    (p := .seq (.op (.inc dst)) (.op (.shr tmp)))
    (fun s' => s'.reg dst ≤ Nat.log 2 v ∧ s'.reg tmp = v / 2 ^ (s'.reg dst + 1) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => Nat.log 2 v - s'.reg dst) 2
    (by
      rintro s' ⟨hj, htmp, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hpow : 2 ^ (s'.reg dst + 1) ≤ v := by
        by_contra hlt
        exact hc (by rw [htmp]; exact Nat.div_eq_of_lt (by omega))
      have hj1 : s'.reg dst + 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hpow
      have hmod : (s'.reg dst + 1) % 2 ^ w = s'.reg dst + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega
      · simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hmod, htmp]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · intro q h1 h2
        simp [Op.sem, setReg, Function.update_apply, h1, h2]
        exact hfr q h1 h2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega)
  obtain ⟨s', t, he, ⟨⟨hj, htmp, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s)))
    ⟨by simp [Op.sem, setReg],
     by simp [Op.sem, setReg, Function.update_apply, hdt, hdt.symm, hvdef],
     by
      intro q h1 h2
      simp [Op.sem, setReg, Function.update_apply, h1, h2],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) he)), ?_, hfr, hih, hcat, hout, ?_⟩
  · have hlt : v < 2 ^ (s'.reg dst + 1) := by
      by_contra hge
      have := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity : 0 < 2 ^ (s'.reg dst + 1))
      omega
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; simpa using hj
    · have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s))).reg dst
        = 0 := by simp [Op.sem, setReg]
    rw [h0] at ht
    omega

/-- `dst := a * b`, clobbering `cnt`. -/
def mulProg (a b dst cnt : Fin R) : Prog R :=
  .seq (.op (.mov cnt a)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero cnt)) (.seq (.op (.add dst b)) (.op (.dec cnt)))))

theorem mulProg_spec (a b dst cnt : Fin R) (h1 : dst ≠ cnt) (h2 : b ≠ dst) (h3 : b ≠ cnt)
    (s : St R) (hv : s.reg a * s.reg b < 2 ^ w) :
    ∃ s' t, Exec x w (mulProg a b dst cnt) s s' t ∧ s'.reg dst = s.reg a * s.reg b ∧
      (∀ q, q ≠ dst → q ≠ cnt → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg a + 5 := by
  generalize hA : s.reg a = A at hv ⊢
  generalize hB : s.reg b = B at hv ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero cnt))
    (p := .seq (.op (.add dst b)) (.op (.dec cnt)))
    (fun s' => s'.reg cnt ≤ A ∧ s'.reg dst = (A - s'.reg cnt) * B ∧ s'.reg b = B ∧
      (∀ q, q ≠ dst → q ≠ cnt → s'.reg q = s.reg q) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => s'.reg cnt) 2
    (by
      rintro s' ⟨hc1, hd, hb, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hstep : (A - s'.reg cnt) * B + B = (A - (s'.reg cnt - 1)) * B := by
        have : A - (s'.reg cnt - 1) = (A - s'.reg cnt) + 1 := by omega
        rw [this]; ring
      have hle : (A - (s'.reg cnt - 1)) * B ≤ A * B := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hmod : ((A - s'.reg cnt) * B + B) % 2 ^ w = (A - (s'.reg cnt - 1)) * B := by
        rw [hstep]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle hv)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, h2, hd, hb, hmod]
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hb]
      · intro q hq1 hq2
        simp [Op.sem, setReg, Function.update_apply, hq1, hq2]
        exact hfr q hq1 hq2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm]; omega)
  obtain ⟨s', t, he, ⟨⟨hc1, hd, hb, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s))
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h1.symm, hA],
     by simp [Op.sem, setReg, Function.update_apply, h2, h3, hB],
     by
      intro q hq1 hq2
      simp [Op.sem, setReg, Function.update_apply, hq1, hq2],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) he), ?_, hfr, hih, hcat, hout, ?_⟩
  · rw [hd, hc]; simp
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.mov cnt a) s)).reg cnt = A := by
      simp [Op.sem, setReg, Function.update_apply, h1.symm, hA]
    rw [h0] at ht
    omega

theorem pow_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧
    (n + 2) * (n + 2) < 2 ^ (2 * logBudget n) ∧ logBudget n ≤ n + 2 := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨h1, ?_, ?_⟩
  · rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' h1 h1
  · have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
    unfold logBudget; omega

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
    rw [← hs1]; simp [Op.sem, setReg, initSt, Function.update_apply, hnd]
  have a1 : s1.reg 1 = n := by
    rw [← hs1]; simp [Op.sem, setReg, initSt, Function.update_apply, hnd]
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
    rw [← hs5]; simp [Op.sem, setReg, Function.update_apply, b3']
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

end CatalyticNC2.SolWidthNc2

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
  refine ⟨8, 2, 3, CatalyticNC2.SolWidthNc2.prog1, 5, by norm_num, by norm_num, ?_⟩
  intro I hI
  dsimp only
  intro τ
  exact CatalyticNC2.SolWidthNc2.main1 I.encode τ
    (CatalyticNC2.SolWidthNc2.encode_length_ge I hI)

