-- Prove2me | solution 2 for CatalyticNC2.l1_width_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:18:46.03763+00:00
-- url     : https://prove2.me/submissions/03404d19-4360-484d-9ecf-e2fc693bd922

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros
import Theorems.hex_5b.hex_c6.Thm_CatalyticLib_logProg_spec
import Theorems.hex_3d.hex_2e.Thm_CatalyticLib_mulProg_spec
import Theorems.hex_39.hex_f7.Thm_CatalyticLib_divProg_spec
import Theorems.hex_66.hex_70.Thm_CatalyticLib_logBudget_facts

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl
open CatalyticLib

namespace CatalyticNC2.LibWidthTradeoff

variable {R : ℕ} {x : List Bool} {w : ℕ}

theorem pow_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧
    (n + 2) * (n + 2) < 2 ^ (2 * logBudget n) ∧ logBudget n ≤ n + 2 := by
  obtain ⟨h1, -, h3, -⟩ := logBudget_facts n
  refine ⟨h1, ?_, h3⟩
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' h1 h1

/-- Count the run of `true`s under the input head into `r`, moving the head right. -/
def countProg (r : Fin R) : Prog R :=
  .loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))

theorem countProg_spec (r : Fin R) (s : St R) (p k : ℕ) (hp : s.ih = p + 1)
    (h1 : ∀ i < k, x[p + i]? = some true) (h2 : x[p + k]? ≠ some true)
    (hv : s.reg r + k < 2 ^ w) :
    ∃ s' t, Exec x w (countProg r) s s' t ∧ s'.reg r = s.reg r + k ∧ s'.ih = p + k + 1 ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 3 * k + 3 := by
  have hloop := Terminates.loop (x := x) (w := w) (c := .inSym (some true))
    (p := .seq (.op (.inc r)) (.op .inR))
    (fun s' => ∃ j, j ≤ k ∧ s'.ih = p + j + 1 ∧ s'.reg r = s.reg r + j ∧
      (∀ q, q ≠ r → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out)
    (fun s' => p + k + 1 - s'.ih) 2
    (by
      rintro s' ⟨j, hj, hih, hr, hfr, hcat, hout⟩ hc
      simp [Cond.eval, inSymAt, hih] at hc
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · have : j = k := le_antisymm hj h
          subst this; exact absurd hc h2
      have hlen : p + j < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hc
        exact absurd hc (by simp)
      have hmod : (s'.reg r + 1) % 2 ^ w = s'.reg r + 1 := Nat.mod_eq_of_lt (by omega)
      have hih' : (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih = p + (j + 1) + 1 := by
        show (if s'.ih ≤ x.length then s'.ih + 1 else s'.ih) = _
        rw [hih, if_pos (by omega)]; omega
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨j + 1, hjk, hih', ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · have : (Op.sem x w .inR (Op.sem x w (.inc r) s')).reg r = (s'.reg r + 1) % 2 ^ w := by
          simp [Op.sem, setReg]
        rw [this, hmod, hr]; omega
      · intro q hq
        simp [Op.sem, setReg, hq]
        exact hfr q hq
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · show p + k + 1 - (Op.sem x w .inR (Op.sem x w (.inc r) s')).ih < p + k + 1 - s'.ih
        rw [hih', hih]; omega)
  obtain ⟨s', t, he, ⟨⟨j, hj, hih, hr, hfr, hcat, hout⟩, hc⟩, ht⟩ := hloop s
    ⟨0, Nat.zero_le _, hp, rfl, fun _ _ => rfl, rfl, rfl⟩
  simp [Cond.eval, inSymAt, hih] at hc
  have hjk : j = k := by
    rcases Nat.lt_or_ge j k with h | h
    · exact absurd (h1 j h) hc
    · exact le_antisymm hj h
  subst hjk
  refine ⟨s', t, he, hr, hih, hfr, hcat, hout, ?_⟩
  rw [hp] at ht
  have : p + j + 1 - (p + 1) + 1 = j + 1 := by omega
  rw [this] at ht
  omega

theorem inc_self (s : St R) (r : Fin R) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem inc_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem add_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.add r t) s).reg r = (s.reg r + s.reg t) % 2 ^ w := by simp [Op.sem, setReg]

theorem add_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.add r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

/-- Wrapper hiding a fact from `omega`'s hypothesis collection. -/
structure Hid (p : Prop) : Prop where
  out : p

theorem getElem_rep (k : ℕ) (rest : List Bool) :
    (∀ i < k, (List.replicate k true ++ false :: rest)[i]? = some true) ∧
    (List.replicate k true ++ false :: rest)[k]? = some false := by
  constructor
  · intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp)]; simp

def prog2 : Prog 16 :=
  .seq (.op .inR) (.seq (countProg 1) (.seq (.op .inR) (.seq (countProg 2)
  (.seq (.op (.mov 3 2)) (.seq (.op (.add 3 1)) (.seq (.op (.dec 3)) (.seq (divProg 3 1 4)
  (.seq (.op (.mov 5 1)) (.seq (.op (.inc 5)) (.seq (.op (.inc 5)) (.seq (logProg 5 6 9)
  (.seq (mulProg 4 6 7 10) (.seq (logProg 0 8 9)
  (.seq (.op (.inc 8)) (.seq (.op (.add 8 1)) (.op (.add 8 7)))))))))))))))))

theorem time_bound (n b D rl L lg ln2 t2 t4 t6 t8 t9 t10 : ℕ)
    (hlen : n = b + D + 2 + rl) (hrest : 4 ≤ rl) (hb : 1 ≤ b) (hbD : b ≤ D)
    (ht2 : t2 ≤ 3 * b + 3) (ht4 : t4 ≤ 3 * D + 3) (ht6 : t6 ≤ 3 * (D + b - 1) + 4)
    (ht8 : t8 ≤ 3 * lg + 6) (ht9 : t9 ≤ 3 * L + 5) (ht10 : t10 ≤ 3 * ln2 + 6)
    (hL' : L ≤ D + b) (hg' : lg ≤ b + 2) (hl3 : ln2 ≤ n + 2) :
    1 + (t2 + (1 + (t4 + (1 + (1 + (1 + (t6 + (1 + (1 + (1 + (t8 + (t9 + (t10 +
      (1 + (1 + 1))))))))))))))) ≤ n ^ 3 := by
  have h8 : 8 ≤ n := by omega
  have h64 : 8 * 8 * n ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul h8 h8) le_rfl
  have hcube : n ^ 3 = n * n * n := by ring
  have hlin : 1 + (t2 + (1 + (t4 + (1 + (1 + (1 + (t6 + (1 + (1 + (1 + (t8 + (t9 + (t10 +
      (1 + (1 + 1))))))))))))))) ≤ 8 * 8 * n := by
    have e6 : t6 ≤ 3 * (D + b) + 1 := by omega
    have e8 : t8 ≤ 3 * b + 12 := by omega
    have e9 : t9 ≤ 3 * (D + b) + 5 := by omega
    have e10 : t10 ≤ 3 * n + 12 := by omega
    clear ht6 ht8 ht9 ht10 hL' hg' hl3 h64 hcube h8
    subst hlen
    linarith
  rw [hcube]
  exact le_trans hlin h64

theorem main2 (x τ : List Bool) (b D : ℕ) (rest : List Bool)
    (hx : x = List.replicate b true ++ false :: (List.replicate D true ++ false :: rest))
    (hb : 1 ≤ b) (hbD : b ≤ D) (hrest : 4 ≤ rest.length) :
    ∃ (sw : St 16) (tw : ℕ), Exec x (2 * logBudget x.length) prog2 (initSt x τ) sw tw ∧
      sw.cat = τ ∧ sw.out = [] ∧
      sw.reg 8 = logBudget x.length + b + (D + (b - 1)) / b * Nat.log 2 (b + 2) ∧
      tw ≤ x.length ^ 3 := by
  have hlen : x.length = b + D + 2 + rest.length := by rw [hx]; simp; omega
  obtain ⟨hb1, hb2⟩ := getElem_rep b (List.replicate D true ++ false :: rest)
  rw [← hx] at hb1 hb2
  obtain ⟨hD1, hD2⟩ := getElem_rep D rest
  have hY : ∀ i, x[b + 1 + i]? = (List.replicate D true ++ false :: rest)[i]? := by
    intro i
    rw [hx, List.getElem?_append_right (by simp; omega)]
    have : b + 1 + i - (List.replicate b true).length = i + 1 := by simp; omega
    rw [this]; rfl
  generalize hnd : x.length = n at hlen ⊢
  generalize hwd : 2 * logBudget n = w
  obtain ⟨hp1, hp2, hp3⟩ := pow_facts n
  rw [hwd] at hp2
  clear hp1 hwd
  have hlbe : Nat.log 2 (n + 2) + 1 = logBudget n := rfl
  have hl3 : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 _
  generalize logBudget n = lb at hlbe hp3 ⊢
  generalize hln : Nat.log 2 (n + 2) = ln2 at hlbe hl3
  have hln' : Hid (Nat.log 2 (n + 2) = ln2) := ⟨hln⟩
  clear hln
  have hsq : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
  have hW : n * n + 4 * n + 4 < 2 ^ w := by omega
  clear hsq hp2
  have hL' : (D + (b - 1)) / b ≤ D + b := by
    have := Nat.div_le_self (D + (b - 1)) b
    omega
  generalize hLd : (D + (b - 1)) / b = L at hL' ⊢
  have hLd' : Hid ((D + (b - 1)) / b = L) := ⟨hLd⟩
  clear hLd
  have hg' : Nat.log 2 (b + 2) ≤ b + 2 := Nat.log_le_self 2 _
  generalize hgd : Nat.log 2 (b + 2) = lg at hg' ⊢
  have hgd' : Hid (Nat.log 2 (b + 2) = lg) := ⟨hgd⟩
  clear hgd
  have hL : L ≤ n := by omega
  have hg : lg ≤ n := by omega
  have hLg : L * lg ≤ n * n := Nat.mul_le_mul hL hg
  -- all arithmetic side conditions, proved while the context is small
  have hc1 : 0 + b < 2 ^ w := by omega
  have hc2 : 0 + D < 2 ^ w := by omega
  have hbn : b + 1 ≤ n := by omega
  have hm5 : (D + b) % 2 ^ w = D + b := Nat.mod_eq_of_lt (by omega)
  have hc3 : D + b - 1 < 2 ^ w := by omega
  have hnum : D + b - 1 = D + (b - 1) := by omega
  have hm7 : (b + 1) % 2 ^ w = b + 1 := Nat.mod_eq_of_lt (by omega)
  have hm7' : (b + 1 + 1) % 2 ^ w = b + 2 := Nat.mod_eq_of_lt (by omega)
  have hc4 : b + 2 < 2 ^ w := by omega
  have hc5 : L * lg < 2 ^ w := by omega
  have hc6 : n + 2 < 2 ^ w := by omega
  have hmA : (ln2 + 1) % 2 ^ w = lb := by
    rw [hlbe]; exact Nat.mod_eq_of_lt (by omega)
  have hmB : (lb + b) % 2 ^ w = lb + b := Nat.mod_eq_of_lt (by omega)
  have hmC : (lb + b + L * lg) % 2 ^ w = lb + b + L * lg := Nat.mod_eq_of_lt (by omega)
  clear hW hLg hL hg hp3 hlbe
  -- inR
  generalize hs1 : Op.sem x w .inR (initSt x τ : St 16) = s1
  have a_ih : s1.ih = 0 + 1 := by rw [← hs1]; simp [Op.sem, initSt]
  have a0 : s1.reg 0 = n + 2 := by rw [← hs1]; simp [Op.sem, initSt, hnd]
  have a1 : s1.reg 1 = 0 := by rw [← hs1]; simp [Op.sem, initSt]
  have a2 : s1.reg 2 = 0 := by rw [← hs1]; simp [Op.sem, initSt]
  have ac : s1.cat = τ := by rw [← hs1]; simp [Op.sem, initSt]
  have ao : s1.out = [] := by rw [← hs1]; simp [Op.sem, initSt]
  -- count b
  obtain ⟨s2, t2, he2, b2, i2, f2, c2, o2, ht2⟩ :=
    countProg_spec (x := x) (w := w) 1 s1 0 b a_ih
      (by intro i hi; rw [Nat.zero_add]; exact hb1 i hi)
      (by rw [Nat.zero_add, hb2]; simp) (by rw [a1]; exact hc1)
  rw [a1, Nat.zero_add] at b2
  rw [Nat.zero_add] at i2
  -- inR
  generalize hs3 : Op.sem x w .inR s2 = s3
  have d_ih : s3.ih = (b + 1) + 1 := by
    rw [← hs3]
    show (if s2.ih ≤ x.length then s2.ih + 1 else s2.ih) = _
    rw [i2, hnd, if_pos hbn]
  have r3 : ∀ q, s3.reg q = s2.reg q := by intro q; rw [← hs3]; rfl
  have dc : s3.cat = s2.cat := by rw [← hs3]; rfl
  have dout : s3.out = s2.out := by rw [← hs3]; rfl
  -- count D
  obtain ⟨s4, t4, he4, b4, -, f4, c4, o4, ht4⟩ :=
    countProg_spec (x := x) (w := w) 2 s3 (b + 1) D d_ih
      (by intro i hi; rw [hY]; exact hD1 i hi)
      (by rw [hY, hD2]; simp)
      (by rw [r3, f2 2 (by decide), a2]; exact hc2)
  rw [r3, f2 2 (by decide), a2, Nat.zero_add] at b4
  have e1 : s4.reg 1 = b := by rw [f4 1 (by decide), r3, b2]
  have e0 : s4.reg 0 = n + 2 := by rw [f4 0 (by decide), r3, f2 0 (by decide), a0]
  -- num := D + b - 1
  generalize hs5 : Op.sem x w (.dec 3) (Op.sem x w (.add 3 1) (Op.sem x w (.mov 3 2) s4)) = s5
  have g3 : s5.reg 3 = D + b - 1 := by
    rw [← hs5]; simp [Op.sem, setReg, b4, e1, hm5]
  have r5 : ∀ q, q ≠ 3 → s5.reg q = s4.reg q := by
    intro q hq; rw [← hs5]; simp [Op.sem, setReg, hq]
  have gc : s5.cat = s4.cat := by rw [← hs5]; rfl
  have gout : s5.out = s4.out := by rw [← hs5]; rfl
  have g1 : s5.reg 1 = b := by rw [r5 1 (by decide), e1]
  -- L := num / b
  obtain ⟨s6, t6, he6, b6, f6, -, c6, o6, ht6⟩ :=
    divProg_spec (x := x) (w := w) 3 1 4 (by decide) (by decide) (by decide) s5
      (by rw [g1]; exact hb) (by rw [g3]; exact hc3)
  rw [g3, g1, hnum, hLd'.out] at b6
  rw [g3] at ht6
  have k1 : s6.reg 1 = b := by rw [f6 1 (by decide) (by decide), g1]
  have k0 : s6.reg 0 = n + 2 := by
    rw [f6 0 (by decide) (by decide), r5 0 (by decide), e0]
  -- reg 5 := b + 2
  generalize hs7 : Op.sem x w (.inc 5) (Op.sem x w (.inc 5) (Op.sem x w (.mov 5 1) s6)) = s7
  have m5 : s7.reg 5 = b + 2 := by
    rw [← hs7]; simp [Op.sem, setReg, k1, hm7, hm7']
  have r7 : ∀ q, q ≠ 5 → s7.reg q = s6.reg q := by
    intro q hq; rw [← hs7]; simp [Op.sem, setReg, hq]
  have mc : s7.cat = s6.cat := by rw [← hs7]; rfl
  have mout : s7.out = s6.out := by rw [← hs7]; rfl
  -- lg := log (b + 2)
  obtain ⟨s8, t8, he8, b8, f8, -, c8, o8, ht8⟩ :=
    logProg_spec (x := x) (w := w) 5 6 9 (by decide) s7 (by rw [m5]; exact hc4)
  rw [m5, hgd'.out] at b8 ht8
  have p4 : s8.reg 4 = L := by
    rw [f8 4 (by decide) (by decide), r7 4 (by decide), b6]
  have p1 : s8.reg 1 = b := by
    rw [f8 1 (by decide) (by decide), r7 1 (by decide), k1]
  have p0 : s8.reg 0 = n + 2 := by
    rw [f8 0 (by decide) (by decide), r7 0 (by decide), k0]
  -- prod := L * lg
  obtain ⟨s9, t9, he9, b9, f9, -, c9, o9, ht9⟩ :=
    mulProg_spec (x := x) (w := w) 4 6 7 10 (by decide) (by decide) (by decide) s8
      (by rw [p4, b8]; exact hc5)
  rw [p4, b8] at b9
  rw [p4] at ht9
  have q1 : s9.reg 1 = b := by rw [f9 1 (by decide) (by decide), p1]
  have q0 : s9.reg 0 = n + 2 := by rw [f9 0 (by decide) (by decide), p0]
  -- log (n + 2)
  obtain ⟨s10, t10, he10, b10, f10, -, c10, o10, ht10⟩ :=
    logProg_spec (x := x) (w := w) 0 8 9 (by decide) s9 (by rw [q0]; exact hc6)
  rw [q0, hln'.out] at b10 ht10
  have u1 : s10.reg 1 = b := by rw [f10 1 (by decide) (by decide), q1]
  have u7 : s10.reg 7 = L * lg := by rw [f10 7 (by decide) (by decide), b9]
  -- final sum
  generalize hs11 : Op.sem x w (.add 8 7) (Op.sem x w (.add 8 1) (Op.sem x w (.inc 8) s10)) = s11
  have v8 : s11.reg 8 = lb + b + L * lg := by
    have h78 : (7 : Fin 16) ≠ 8 := by decide
    have h18 : (1 : Fin 16) ≠ 8 := by decide
    rw [← hs11, add_self, add_ne _ _ _ _ h78, add_self, inc_self, inc_ne _ _ _ h18,
      inc_ne _ _ _ h78, b10, u1, u7, hmA, hmB, hmC]
  have vc : s11.cat = τ := by
    rw [← hs11]
    show s10.cat = τ
    rw [c10, c9, c8, mc, c6, gc, c4, dc, c2, ac]
  have vout : s11.out = [] := by
    rw [← hs11]
    show s10.out = []
    rw [o10, o9, o8, mout, o6, gout, o4, dout, o2, ao]
  have htime := time_bound n b D rest.length L lg ln2 t2 t4 t6 t8 t9 t10 hlen hrest hb hbD
    ht2 ht4 ht6 ht8 ht9 ht10 hL' hg' hl3
  subst hs1 hs3 hs5 hs7 hs11
  exact ⟨_, _, .seq (.op _ _) (.seq he2 (.seq (.op _ _) (.seq he4 (.seq (.op _ _)
    (.seq (.op _ _) (.seq (.op _ _) (.seq he6 (.seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _)
    (.seq he8 (.seq he9 (.seq he10 (.seq (.op _ _) (.seq (.op _ _) (.op _ _)))))))))))))))),
    vc, vout, v8, htime⟩

end CatalyticNC2.LibWidthTradeoff

theorem solution :
    ∃ (R c k : ℕ) (Wd : CatalyticMatching.Impl.Prog R) (ρ : Fin R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool,
          ∃ (sw : CatalyticMatching.Impl.St R) (tw : ℕ),
            CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget n) Wd
              (CatalyticMatching.Impl.initSt x τ) sw tw ∧
            sw.cat = τ ∧ sw.out = [] ∧
            sw.reg ρ = CatalyticMatching.General.logBudget n + b + L * Nat.log 2 (b + 2) ∧
            tw ≤ n ^ k := by
  refine ⟨16, 2, 3, CatalyticNC2.LibWidthTradeoff.prog2, 8, by norm_num, by norm_num, ?_⟩
  intro b I hI hb hbD
  dsimp only
  intro τ
  refine CatalyticNC2.LibWidthTradeoff.main2 (unary b ++ I.encode) τ b I.depthBound
    (unary I.gates.length ++ I.gates.flatMap Gate.encode ++ unary I.input.length ++ I.input ++
      unary I.output) ?_ hb hbD ?_
  · simp [Instance.encode, unary]
  · obtain ⟨ho, _⟩ := hI
    simp only [unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega


