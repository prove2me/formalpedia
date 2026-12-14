-- Prove2me | solution 1 for CatalyticNC2.l1_program_nc2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:20:50.317535+00:00
-- url     : https://prove2.me/submissions/66168901-ff4f-4ecd-a8fa-9f2d0f0b436a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Theorems.hex_7f.hex_f8.Thm_CatalyticNC2_l1_core_home

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolProgNc2

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- `q := num / b`, clobbering `num`. -/
def divProg (num b q : Fin R) : Prog R :=
  .seq (.op (.clr q)) (.loop (.neg (.lt num b)) (.seq (.op (.sub num b)) (.op (.inc q))))

theorem divProg_spec (num b q : Fin R) (h1 : num ≠ q) (h2 : b ≠ q) (h3 : b ≠ num) (s : St R)
    (hb : 0 < s.reg b) (hv : s.reg num < 2 ^ w) :
    ∃ s' t, Exec x w (divProg num b q) s s' t ∧ s'.reg q = s.reg num / s.reg b ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg num + 4 := by
  generalize hM : s.reg num = M at hv ⊢
  generalize hB : s.reg b = B at hb ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt num b))
    (p := .seq (.op (.sub num b)) (.op (.inc q)))
    (fun s' => s'.reg num + s'.reg q * B = M ∧ s'.reg b = B ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => s'.reg num) 2
    (by
      rintro s' ⟨hinv, hbb, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hbb] at hc
      have hq : s'.reg q ≤ s'.reg q * B := Nat.le_mul_of_pos_right _ hb
      have hmod : (s'.reg q + 1) % 2 ^ w = s'.reg q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb, hmod]
        rw [add_one_mul]; omega
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hbb]
      · intro r hr1 hr2
        simp [Op.sem, setReg, Function.update_apply, hr1, hr2]
        exact hfr r hr1 hr2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb]; omega)
  obtain ⟨s', t, he, ⟨⟨hinv, hbb, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr q) s)
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1, hM],
     by simp [Op.sem, setReg, Function.update_apply, h2, hB],
     by
      intro r hr1 hr2
      simp [Op.sem, setReg, Function.update_apply, hr1],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', decide_eq_true_eq, hbb] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, hfr, hih, hcat, hout, ?_⟩
  · rw [← hinv, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, Nat.zero_add]
  · have h0 : (Op.sem x w (.clr q) s).reg num = M := by
      simp [Op.sem, setReg, Function.update_apply, h1, hM]
    rw [h0] at ht
    omega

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
        simp [Op.sem, setReg, Function.update_apply, hq]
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

/-- The operation does not move the catalytic head. -/
def opNoCat : Op R → Prop
  | .catL => False
  | .catR => False
  | _ => True

/-- The program never moves the catalytic head. -/
def noCat : Prog R → Prop
  | .skip => True
  | .op o => opNoCat o
  | .seq p q => noCat p ∧ noCat q
  | .ite _ p q => noCat p ∧ noCat q
  | .loop _ p => noCat p

theorem exec_ch_eq {P : Prog R} {s s' : St R} {t : ℕ} (he : Exec x w P s s' t)
    (h : noCat P) : s'.ch = s.ch := by
  induction he with
  | skip => rfl
  | op o s =>
    simp only [noCat] at h
    cases o <;> simp_all [opNoCat, Op.sem, setReg]
  | seq _ _ ih₁ ih₂ =>
    simp only [noCat] at h
    rw [ih₂ h.2, ih₁ h.1]
  | iteT _ _ ih =>
    simp only [noCat] at h
    exact ih h.1
  | iteF _ _ ih =>
    simp only [noCat] at h
    exact ih h.2
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ =>
    have h' := h
    simp only [noCat] at h'
    rw [ih₂ h, ih₁ h']

theorem getElem_rep (k : ℕ) (rest : List Bool) :
    (∀ i < k, (List.replicate k true ++ false :: rest)[i]? = some true) ∧
    (List.replicate k true ++ false :: rest)[k]? = some false := by
  constructor
  · intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp)]; simp

theorem rg_ne' {i j : ℕ} (hi : i < NR) (hj : j < NR) (hij : i ≠ j) : rg i ≠ rg j := by
  intro h
  have := congrArg Fin.val h
  rw [rg_val hi, rg_val hj] at this
  exact hij this

theorem inc_self (s : St R) (r : Fin R) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem inc_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem mov_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.mov r t) s).reg r = s.reg t := by simp [Op.sem, setReg]

theorem mov_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.mov r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem add_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.add r t) s).reg r = (s.reg r + s.reg t) % 2 ^ w := by simp [Op.sem, setReg]

theorem add_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.add r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem dec_self (s : St R) (r : Fin R) :
    (Op.sem x w (.dec r) s).reg r = s.reg r - 1 := by simp [Op.sem, setReg]

theorem dec_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.dec r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem init_reg0 (x τ : List Bool) : (initSt x τ : St NR).reg (rg 0) = x.length + 2 := by
  simp [initSt, rg]

theorem init_regk (x τ : List Bool) (k : ℕ) (hk : 0 < k) (hk' : k < NR) :
    (initSt x τ : St NR).reg (rg k) = 0 := by
  have : (rg k).val ≠ 0 := by rw [rg_val hk']; omega
  show (if (rg k).val = 0 then x.length + 2 else 0) = 0
  rw [if_neg this]

theorem init_regOK (x τ : List Bool) (w : ℕ) (h : x.length + 2 < 2 ^ w) :
    RegOK w (initSt x τ) := by
  intro q
  simp only [initSt]
  split_ifs <;> omega

theorem pow_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧ logBudget n ≤ n + 2 ∧ 1 ≤ logBudget n := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨h1, ?_, ?_⟩
  · have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
    unfold logBudget; omega
  · unfold logBudget; omega

theorem ceil_mul_ge (D b : ℕ) (hb : 1 ≤ b) : D ≤ (D + (b - 1)) / b * b := by
  have h1 := Nat.div_add_mod (D + (b - 1)) b
  have h2 := Nat.mod_lt (D + (b - 1)) (show 0 < b by omega)
  rw [Nat.mul_comm] at h1
  omega

theorem encode_shape (I : Instance) (h : I.Valid) :
    ∃ rest : List Bool, I.encode = List.replicate I.depthBound true ++ false :: rest ∧
      4 ≤ rest.length := by
  refine ⟨unary I.gates.length ++ I.gates.flatMap Gate.encode ++ unary I.input.length ++
    I.input ++ unary I.output, ?_, ?_⟩
  · simp [Instance.encode, unary]
  · obtain ⟨ho, _⟩ := h
    simp only [unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega

theorem add_le_mul' (t₁ t₂ A B : ℕ) (hA : 1 ≤ A) (h1 : t₁ + 1 ≤ B) (h2 : t₂ ≤ A) :
    t₁ + t₂ ≤ B * A := by
  calc t₁ + t₂ ≤ t₁ * A + A := Nat.add_le_add (Nat.le_mul_of_pos_right _ hA) h2
    _ = (t₁ + 1) * A := by ring
    _ ≤ B * A := Nat.mul_le_mul_right _ h1

/-- With `rg 1 = b` and the head just before a run of `D` ones: `rg 2 := ⌈D / b⌉`,
clobbering `rg 4`. -/
def tailProg : Prog NR :=
  .seq (.op .inR) (.seq (countProg (rg 4)) (.seq (.op (.add (rg 4) (rg 1)))
    (.seq (.op (.dec (rg 4))) (divProg (rg 4) (rg 1) (rg 2)))))

theorem tail_spec (s : St NR) (p D b : ℕ) (hih : s.ih = p) (hp : p ≤ x.length)
    (h1 : ∀ i < D, x[p + i]? = some true) (h2 : x[p + D]? ≠ some true)
    (h4 : s.reg (rg 4) = 0) (hb : s.reg (rg 1) = b) (hb1 : 1 ≤ b) (hv : D + b < 2 ^ w) :
    ∃ s' t, Exec x w tailProg s s' t ∧ s'.reg (rg 2) = (D + (b - 1)) / b ∧
      (∀ q, q ≠ rg 2 → q ≠ rg 4 → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      t ≤ 6 * (D + b) + 10 := by
  have h41 : rg 4 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h42 : rg 4 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h12 : rg 1 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  generalize hs1 : Op.sem x w .inR s = s1
  have a_ih : s1.ih = p + 1 := by
    rw [← hs1]
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) = _
    rw [hih, if_pos hp]
  have r1 : ∀ q, s1.reg q = s.reg q := by intro q; rw [← hs1]; rfl
  have c1 : s1.cat = s.cat := by rw [← hs1]; rfl
  have o1 : s1.out = s.out := by rw [← hs1]; rfl
  obtain ⟨s2, t2, he2, b2, -, f2, c2, o2, ht2⟩ :=
    countProg_spec (x := x) (w := w) (rg 4) s1 p D a_ih h1 h2 (by rw [r1, h4]; omega)
  rw [r1, h4, Nat.zero_add] at b2
  have e1 : s2.reg (rg 1) = b := by rw [f2 _ h41.symm, r1, hb]
  generalize hs3 : Op.sem x w (.dec (rg 4)) (Op.sem x w (.add (rg 4) (rg 1)) s2) = s3
  have g4 : s3.reg (rg 4) = D + (b - 1) := by
    rw [← hs3, dec_self, add_self, b2, e1, Nat.mod_eq_of_lt hv]
    omega
  have r3 : ∀ q, q ≠ rg 4 → s3.reg q = s2.reg q := by
    intro q hq; rw [← hs3, dec_ne _ _ _ hq, add_ne _ _ _ _ hq]
  have c3 : s3.cat = s2.cat := by rw [← hs3]; rfl
  have o3 : s3.out = s2.out := by rw [← hs3]; rfl
  have g1 : s3.reg (rg 1) = b := by rw [r3 _ h41.symm, e1]
  obtain ⟨s4, t4, he4, b4, f4, -, c4, o4, ht4⟩ :=
    divProg_spec (x := x) (w := w) (rg 4) (rg 1) (rg 2) h42 h12 h41.symm s3
      (by rw [g1]; exact hb1) (by rw [g4]; omega)
  rw [g4, g1] at b4
  rw [g4] at ht4
  subst hs1 hs3
  refine ⟨s4, _, .seq (.op _ _) (.seq he2 (.seq (.op _ _) (.seq (.op _ _) he4))), b4,
    ?_, ?_, ?_, ?_⟩
  · intro q hq2 hq4
    rw [f4 q hq2 hq4, r3 q hq4, f2 q hq4, r1]
  · rw [c4, c3, c2, c1]
  · rw [o4, o3, o2, o1]
  · omega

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

/-- Setup choosing the slab depth: `rg 1 := logBudget n`, `rg 2 := ⌈D / rg 1⌉`,
clobbering `rg 4` and `rg 5`. -/
def setup2 : Prog NR :=
  .seq (logProg (rg 0) (rg 1) (rg 5)) (.seq (.op (.inc (rg 1))) tailProg)

theorem setup2_spec (x τ : List Bool) (D : ℕ) (rest : List Bool)
    (hx : x = List.replicate D true ++ false :: rest) (w : ℕ)
    (hw : 2 * (x.length + 2) < 2 ^ w) :
    ∃ (s : St NR) (t : ℕ), Exec x w setup2 (initSt x τ) s t ∧
      s.reg (rg 0) = x.length + 2 ∧ s.reg (rg 1) = logBudget x.length ∧
      s.reg (rg 2) = (D + (logBudget x.length - 1)) / logBudget x.length ∧
      s.reg (rg 3) = 0 ∧ s.cat = τ ∧ s.out = [] ∧ t ≤ 15 * x.length + 35 := by
  have hlen : x.length = D + 1 + rest.length := by rw [hx]; simp; omega
  obtain ⟨hD1, hD2⟩ := getElem_rep D rest
  rw [← hx] at hD1 hD2
  obtain ⟨-, hp2, hp3⟩ := pow_facts x.length
  have hlbe : Nat.log 2 (x.length + 2) + 1 = logBudget x.length := rfl
  have h01 : rg 0 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h02 : rg 0 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h04 : rg 0 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h05 : rg 0 ≠ rg 5 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h12 : rg 1 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h14 : rg 1 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h15 : rg 1 ≠ rg 5 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h31 : rg 3 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h32 : rg 3 ≠ rg 2 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h34 : rg 3 ≠ rg 4 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h35 : rg 3 ≠ rg 5 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h41 : rg 4 ≠ rg 1 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have h45 : rg 4 ≠ rg 5 := rg_ne' (by norm_num) (by norm_num) (by norm_num)
  have z3 : (initSt x τ : St NR).reg (rg 3) = 0 := init_regk x τ 3 (by norm_num) (by norm_num)
  have z4 : (initSt x τ : St NR).reg (rg 4) = 0 := init_regk x τ 4 (by norm_num) (by norm_num)
  have hm : (Nat.log 2 (x.length + 2) + 1) % 2 ^ w = logBudget x.length := by
    rw [hlbe]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s1, t1, he1, b1, f1, i1, c1, o1, ht1⟩ :=
    logProg_spec (x := x) (w := w) (rg 0) (rg 1) (rg 5) h15 (initSt x τ)
      (by rw [init_reg0]; omega)
  rw [init_reg0] at b1 ht1
  generalize hs2 : Op.sem x w (.inc (rg 1)) s1 = s2
  have b2 : s2.reg (rg 1) = logBudget x.length := by
    rw [← hs2, inc_self, b1, hm]
  have r2 : ∀ q, q ≠ rg 1 → s2.reg q = s1.reg q := by
    intro q hq; rw [← hs2, inc_ne _ _ _ hq]
  have i2 : s2.ih = 0 := by rw [← hs2]; exact i1
  have c2 : s2.cat = s1.cat := by rw [← hs2]; rfl
  have o2 : s2.out = s1.out := by rw [← hs2]; rfl
  obtain ⟨s3, t3, he3, b3, f3, c3, o3, ht3⟩ :=
    tail_spec (x := x) (w := w) s2 0 D (logBudget x.length) i2 (Nat.zero_le _)
      (by intro i hi; rw [Nat.zero_add]; exact hD1 i hi)
      (by rw [Nat.zero_add, hD2]; simp)
      (by rw [r2 _ h41, f1 _ h41 h45, z4]) b2 hp3 (by omega)
  subst hs2
  refine ⟨s3, _, .seq he1 (.seq (.op _ _) he3), ?_, ?_, b3, ?_, ?_, ?_, ?_⟩
  · rw [f3 _ h02 h04, r2 _ h01, f1 _ h01 h05, init_reg0]
  · rw [f3 _ h12 h14, b2]
  · rw [f3 _ h32 h34, r2 _ h31, f1 _ h31 h35, z3]
  · rw [c3, c2, c1]; rfl
  · rw [o3, o2, o1]; rfl
  · have := Nat.log_le_self 2 (x.length + 2)
    omega

theorem setup2_noCat : noCat setup2 := by
  simp [setup2, logProg, tailProg, countProg, divProg, noCat, opNoCat]

theorem L_le (D b ℓ : ℕ) (hℓ : 0 < ℓ) (hb : ℓ ≤ b) : (D + (b - 1)) / b ≤ D / ℓ + 1 := by
  have hb0 : 0 < b := by omega
  have h1 : (D + (b - 1)) / b ≤ (D + b) / b := Nat.div_le_div_right (by omega)
  have h2 : (D + b) / b = D / b + 1 := Nat.add_div_right D hb0
  have h3 : D / b ≤ D / ℓ := Nat.div_le_div_left hb hℓ
  omega

theorem log_facts (n : ℕ) (hn : 5 ≤ n) :
    2 ≤ Nat.log 2 n ∧ 1 ≤ Nat.log 2 (Nat.log 2 n) ∧ Nat.log 2 n + 1 ≤ logBudget n ∧
    Nat.log 2 (logBudget n + 2) ≤ 3 * Nat.log 2 (Nat.log 2 n) ∧
    Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n ∧ 2 ^ logBudget n ≤ n ^ 2 := by
  have h2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hn)
  have h1 : 1 ≤ Nat.log 2 (Nat.log 2 n) :=
    Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact h2)
  have h3 : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have h4 : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 1 := by
    have e := Nat.log_mul_base (b := 2) (n := n) (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show n + 2 ≤ n * 2 by omega)
    omega
  have h5 : Nat.log 2 (logBudget n + 2) ≤ Nat.log 2 (Nat.log 2 n) + 2 := by
    have e1 := Nat.log_mul_base (b := 2) (n := Nat.log 2 n) (by norm_num) (by omega)
    have e2 := Nat.log_mul_base (b := 2) (n := Nat.log 2 n * 2) (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2)
      (show logBudget n + 2 ≤ Nat.log 2 n * 2 * 2 by unfold logBudget; omega)
    omega
  have h6 : 2 ^ logBudget n ≤ n ^ 2 := by
    have e1 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have e2 : n ^ 2 = n * n := by ring
    have e3 : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
    unfold logBudget
    rw [pow_succ]
    omega
  exact ⟨h2, h1, by unfold logBudget; omega, by omega, Nat.log_le_self 2 _, h6⟩

theorem tape2 (n k₀ L T : ℕ) (hn : 5 ≤ n) (hL : L + 1 ≤ n) (hT : n ^ (3 * k₀ + 1) ≤ T) :
    (L + 1) * n ^ k₀ * 2 ^ (k₀ * logBudget n) ≤ T := by
  obtain ⟨-, -, -, -, -, h6⟩ := log_facts n hn
  have h4 : 2 ^ (k₀ * logBudget n) ≤ n ^ (2 * k₀) := by
    calc 2 ^ (k₀ * logBudget n) = (2 ^ logBudget n) ^ k₀ := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (n ^ 2) ^ k₀ := Nat.pow_le_pow_left h6 _
      _ = n ^ (2 * k₀) := by rw [← pow_mul]
  calc (L + 1) * n ^ k₀ * 2 ^ (k₀ * logBudget n) ≤ n * n ^ k₀ * n ^ (2 * k₀) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hL) h4
    _ = n ^ (3 * k₀ + 1) := by ring
    _ ≤ T := hT

theorem time2 (n k₀ K E t₁ t₂ : ℕ) (hn : 5 ≤ n) (hE : E ≤ K * logBudget n)
    (h1 : t₁ ≤ 15 * n + 35) (h2 : t₂ ≤ n ^ k₀ * 2 ^ (k₀ * E)) :
    t₁ + t₂ ≤ n ^ (k₀ + 2 * k₀ * K + 3) := by
  obtain ⟨-, -, -, -, -, h6⟩ := log_facts n hn
  have hn0 : 0 < n := by omega
  have hA : 1 ≤ n ^ k₀ * 2 ^ (k₀ * E) :=
    Nat.mul_pos (Nat.pow_pos hn0) (Nat.pow_pos (by norm_num))
  have h25 : 5 * 5 * n ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul hn hn) le_rfl
  have h3 : t₁ + 1 ≤ n ^ 3 := by
    have : n ^ 3 = n * n * n := by ring
    omega
  have hexp : k₀ * E ≤ logBudget n * (k₀ * K) := by
    calc k₀ * E ≤ k₀ * (K * logBudget n) := Nat.mul_le_mul_left _ hE
      _ = logBudget n * (k₀ * K) := by ring
  have h4 : 2 ^ (k₀ * E) ≤ n ^ (2 * k₀ * K) := by
    calc 2 ^ (k₀ * E) ≤ 2 ^ (logBudget n * (k₀ * K)) :=
          Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 ^ logBudget n) ^ (k₀ * K) := pow_mul _ _ _
      _ ≤ (n ^ 2) ^ (k₀ * K) := Nat.pow_le_pow_left h6 _
      _ = n ^ (2 * k₀ * K) := by rw [← pow_mul, Nat.mul_assoc]
  calc t₁ + t₂ ≤ n ^ 3 * (n ^ k₀ * 2 ^ (k₀ * E)) := add_le_mul' _ _ _ _ hA h3 h2
    _ ≤ n ^ 3 * (n ^ k₀ * n ^ (2 * k₀ * K)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = n ^ (k₀ + 2 * k₀ * K + 3) := by ring

theorem wrap2 (x τ : List Bool) (D : ℕ) (rest : List Bool)
    (hx : x = List.replicate D true ++ false :: rest) (hrest : 4 ≤ rest.length)
    (core : Prog NR) (c₀ k₀ : ℕ) (v : Bool)
    (hc : ∀ (b L w : ℕ), 1 ≤ b → D ≤ L * b →
      c₀ * (logBudget x.length + b + L * Nat.log 2 (b + 2)) ≤ w →
      ∀ s : St NR, RegOK w s → s.reg (rg 0) = x.length + 2 → s.reg (rg 1) = b →
        s.reg (rg 2) = L → s.reg (rg 3) = 0 → s.ih ≤ x.length + 1 →
        s.ch = 0 → (L + 1) * x.length ^ k₀ * 2 ^ (k₀ * b) ≤ s.cat.length →
        Terminates x w core s (fun s' => s'.cat = s.cat ∧ s'.out = s.out ++ [v])
          (x.length ^ k₀ * 2 ^ (k₀ * (b + L * Nat.log 2 (b + 2)))))
    (w : ℕ) (hw1 : 2 * logBudget x.length ≤ w)
    (hw2 : c₀ * (logBudget x.length + logBudget x.length +
      (D + (logBudget x.length - 1)) / logBudget x.length *
        Nat.log 2 (logBudget x.length + 2)) ≤ w)
    (hτ : x.length ^ (3 * k₀ + 1) ≤ τ.length) :
    ∃ (s' : St NR) (t₁ t₂ : ℕ),
      Exec x w (.seq setup2 core) (initSt x τ) s' (t₁ + t₂) ∧ s'.cat = τ ∧ s'.out = [v] ∧
      t₁ ≤ 15 * x.length + 35 ∧
      t₂ ≤ x.length ^ k₀ * 2 ^ (k₀ * (logBudget x.length +
        (D + (logBudget x.length - 1)) / logBudget x.length *
          Nat.log 2 (logBudget x.length + 2))) := by
  have hlen : x.length = D + 1 + rest.length := by rw [hx]; simp; omega
  have hn : 5 ≤ x.length := by omega
  obtain ⟨hp1, hp2, hp3⟩ := pow_facts x.length
  have hpw : 2 ^ (logBudget x.length + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hpw
  obtain ⟨s₁, t₁, he₁, r0, r1, r2, r3, hcat, hout, ht₁⟩ :=
    setup2_spec x τ D rest hx w (by omega)
  have hok : RegOK w s₁ := he₁.regOK (init_regOK x τ w (by omega))
  have hh := he₁.heads (show (initSt x τ : St NR).ih ≤ x.length + 1 by simp [initSt])
    (show (initSt x τ : St NR).ch ≤ (initSt x τ : St NR).cat.length by simp [initSt])
  have hch : s₁.ch = 0 := by rw [exec_ch_eq he₁ setup2_noCat]; rfl
  have hDL := ceil_mul_ge D (logBudget x.length) hp3
  have hL1 : (D + (logBudget x.length - 1)) / logBudget x.length + 1 ≤ x.length := by
    have := L_le D (logBudget x.length) 1 (by norm_num) hp3
    rw [Nat.div_one] at this
    omega
  obtain ⟨s', t₂, he₂, ⟨hc', ho'⟩, ht₂⟩ :=
    hc (logBudget x.length) _ w hp3 hDL hw2 s₁ hok r0 r1 r2 r3 hh.1 hch
      (by rw [hcat]; exact tape2 x.length k₀ _ τ.length hn hL1 hτ)
  exact ⟨s', t₁, t₂, .seq he₁ he₂, by rw [hc', hcat], by rw [ho', hout]; rfl, ht₁, ht₂⟩

theorem width3 (a n D : ℕ) (hn : 5 ≤ n) (hD : D ≤ a * (Nat.log 2 n) ^ 2) :
    logBudget n + logBudget n +
      (D + (logBudget n - 1)) / logBudget n * Nat.log 2 (logBudget n + 2) ≤
      (3 * a + 5) * (logBudget n * Nat.log 2 (Nat.log 2 n)) := by
  obtain ⟨h2, h1, h3, h5, h6, -⟩ := log_facts n hn
  have hL := L_le D (logBudget n) (Nat.log 2 n) (by omega) (by omega)
  have hq : D / Nat.log 2 n ≤ a * Nat.log 2 n :=
    Nat.div_le_of_le_mul (by
      calc D ≤ a * (Nat.log 2 n) ^ 2 := hD
        _ = Nat.log 2 n * (a * Nat.log 2 n) := by ring)
  generalize logBudget n = b at *
  generalize (D + (b - 1)) / b = L at *
  generalize Nat.log 2 (b + 2) = lg at *
  generalize Nat.log 2 (Nat.log 2 n) = lam at *
  generalize Nat.log 2 n = ℓ at *
  generalize D / ℓ = q at *
  have h7 : L * lg ≤ (q + 1) * (3 * lam) := Nat.mul_le_mul hL h5
  have e1 : q * lam ≤ a * ℓ * lam := Nat.mul_le_mul_right _ hq
  have e2 : a * ℓ * lam ≤ a * b * lam :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e3 : lam ≤ b * lam := Nat.le_mul_of_pos_left _ (by omega)
  have e4 : b ≤ b * lam := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

end CatalyticNC2.SolProgNc2

open CatalyticNC2.SolProgNc2 in
theorem solution (a : ℕ) :
    ∃ (R c e k : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, n ^ e ≤ τ.length →
          ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
            CatalyticMatching.Impl.Exec I.encode
              (c * (CatalyticMatching.General.logBudget n * Nat.log 2 (Nat.log 2 n))) P
              (CatalyticMatching.Impl.initSt I.encode τ) s' t ∧
            s'.cat = τ ∧ s'.out = [I.value] ∧
            t ≤ n ^ (k * Nat.log 2 (Nat.log 2 n)) := by
  obtain ⟨core, c₀, k₀, hcore⟩ := l1_core_home
  refine ⟨NR, c₀ * (3 * a + 5) + 2, 3 * k₀ + 1, k₀ + 2 * k₀ * (3 * a + 5) + 3,
    .seq setup2 core, by norm_num, by omega, ?_⟩
  intro I hI
  dsimp only
  intro hD τ hτ
  obtain ⟨rest, hxI, hrest⟩ := encode_shape I hI
  have hn : 5 ≤ I.encode.length := by rw [hxI]; simp; omega
  have hc := hcore [] I hI
  simp only [List.nil_append, List.length_nil] at hc
  have hW := width3 a I.encode.length I.depthBound hn hD
  obtain ⟨-, hl1, -, -, -, -⟩ := log_facts I.encode.length hn
  have hlam : logBudget I.encode.length ≤
      logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length) :=
    Nat.le_mul_of_pos_right _ hl1
  have hw1 : 2 * logBudget I.encode.length ≤ (c₀ * (3 * a + 5) + 2) *
      (logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length)) :=
    Nat.mul_le_mul (by omega) hlam
  have hw2 : c₀ * (logBudget I.encode.length + logBudget I.encode.length +
      (I.depthBound + (logBudget I.encode.length - 1)) / logBudget I.encode.length *
        Nat.log 2 (logBudget I.encode.length + 2)) ≤
      (c₀ * (3 * a + 5) + 2) *
        (logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length)) := by
    calc _ ≤ c₀ * ((3 * a + 5) *
          (logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length))) :=
          Nat.mul_le_mul_left _ hW
      _ = c₀ * (3 * a + 5) *
          (logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length)) :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s', t₁, t₂, he, hcat, hout, ht₁, ht₂⟩ :=
    wrap2 I.encode τ I.depthBound rest hxI hrest core c₀ k₀ I.value hc _ hw1 hw2 hτ
  refine ⟨s', t₁ + t₂, he, hcat, hout, ?_⟩
  have hE : logBudget I.encode.length +
      (I.depthBound + (logBudget I.encode.length - 1)) / logBudget I.encode.length *
        Nat.log 2 (logBudget I.encode.length + 2) ≤
      (3 * a + 5) * Nat.log 2 (Nat.log 2 I.encode.length) * logBudget I.encode.length := by
    calc _ ≤ (3 * a + 5) *
          (logBudget I.encode.length * Nat.log 2 (Nat.log 2 I.encode.length)) :=
          le_trans (by omega) hW
      _ = _ := by ring
  have h1 := time2 _ k₀ ((3 * a + 5) * Nat.log 2 (Nat.log 2 I.encode.length)) _ t₁ t₂ hn hE
    ht₁ ht₂
  refine le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
  have e1 : k₀ ≤ k₀ * Nat.log 2 (Nat.log 2 I.encode.length) := Nat.le_mul_of_pos_right _ hl1
  calc k₀ + 2 * k₀ * ((3 * a + 5) * Nat.log 2 (Nat.log 2 I.encode.length)) + 3
      ≤ k₀ * Nat.log 2 (Nat.log 2 I.encode.length) +
        2 * k₀ * ((3 * a + 5) * Nat.log 2 (Nat.log 2 I.encode.length)) +
        3 * Nat.log 2 (Nat.log 2 I.encode.length) := by omega
    _ = (k₀ + 2 * k₀ * (3 * a + 5) + 3) * Nat.log 2 (Nat.log 2 I.encode.length) := by ring
