-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_att
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:22.82993+00:00
-- url     : https://prove2.me/submissions/bdf2a757-6878-40dd-9c14-c4e6b0013a54

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR


set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.PR

structure ZS where
  v : Fin NV → ℤ
  a : Fin NA → ℕ → ℤ
  e : ℕ → ℤ

def ZS.emb (w : ℕ) (Z : ZS) : St w :=
  ⟨fun x => iv w (Z.v x), fun t k => iv w (Z.a t k), fun n => iv w (Z.e n)⟩

def ZS.setv (Z : ZS) (x : Fin NV) (u : ℤ) : ZS := ⟨Function.update Z.v x u, Z.a, Z.e⟩
def ZS.seta (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : ZS :=
  ⟨Z.v, Function.update Z.a t (Function.update (Z.a t) k u), Z.e⟩
def ZS.sete (Z : ZS) (n : ℕ) (u : ℤ) : ZS := ⟨Z.v, Z.a, Function.update Z.e n u⟩

@[simp] theorem ZS.setv_v (Z : ZS) (x : Fin NV) (u : ℤ) (y : Fin NV) :
    (Z.setv x u).v y = if y = x then u else Z.v y := by
  simp [ZS.setv, Function.update_apply]
@[simp] theorem ZS.setv_a (Z : ZS) (x : Fin NV) (u : ℤ) : (Z.setv x u).a = Z.a := rfl
@[simp] theorem ZS.setv_e (Z : ZS) (x : Fin NV) (u : ℤ) : (Z.setv x u).e = Z.e := rfl
@[simp] theorem ZS.seta_v (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : (Z.seta t k u).v = Z.v := rfl
@[simp] theorem ZS.seta_e (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : (Z.seta t k u).e = Z.e := rfl
@[simp] theorem ZS.seta_a (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) (s : Fin NA) (l : ℕ) :
    (Z.seta t k u).a s l = if s = t ∧ l = k then u else Z.a s l := by
  simp only [ZS.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem ZS.sete_v (Z : ZS) (n : ℕ) (u : ℤ) : (Z.sete n u).v = Z.v := rfl
@[simp] theorem ZS.sete_a (Z : ZS) (n : ℕ) (u : ℤ) : (Z.sete n u).a = Z.a := rfl

theorem ZS.emb_setv (w : ℕ) (Z : ZS) (x : Fin NV) (u : ℤ) :
    (Z.setv x u).emb w = (Z.emb w).setv x (iv w u) := by
  simp only [ZS.emb, ZS.setv, St.setv]; congr 1; funext y
  simp only [Function.update_apply]; split_ifs <;> rfl

theorem ZS.emb_seta (w : ℕ) (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) :
    (Z.seta t k u).emb w = (Z.emb w).seta t k (iv w u) := by
  simp only [ZS.emb, ZS.seta, St.seta]; congr 1; funext s l
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k
    · subst hl; simp
    · simp [Function.update_apply, hl]
  · simp [Function.update_apply, hs]

theorem ZS.emb_sete (w : ℕ) (Z : ZS) (n : ℕ) (u : ℤ) :
    (Z.sete n u).emb w = (Z.emb w).sete n (iv w u) := by
  simp only [ZS.emb, ZS.sete, St.sete]; congr 1; funext y
  simp only [Function.update_apply]; split_ifs <;> rfl

theorem iv_udiv {w : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < 2 ^ (w - 1)) (hb : 0 ≤ b)
    (hb' : b < 2 ^ (w - 1)) : iv w a / iv w b = iv w (a / b) := by
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  apply BitVec.eq_of_toNat_eq
  have hd : ((a' : ℤ) / (b' : ℤ)) = ((a' / b' : ℕ) : ℤ) := by push_cast; rfl
  have hle : a' / b' ≤ a' := Nat.div_le_self _ _
  rw [BitVec.toNat_udiv, toNat_iv ha (by linarith), toNat_iv hb (by linarith), hd,
    toNat_iv (by positivity) (by push_cast; omega)]
  simp only [Int.toNat_natCast]

theorem iv_umod {w : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < 2 ^ (w - 1)) (hb : 0 ≤ b)
    (hb' : b < 2 ^ (w - 1)) : iv w a % iv w b = iv w (a % b) := by
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  apply BitVec.eq_of_toNat_eq
  have hd : ((a' : ℤ) % (b' : ℤ)) = ((a' % b' : ℕ) : ℤ) := by push_cast; rfl
  have hle : a' % b' ≤ a' := Nat.mod_le _ _
  rw [BitVec.toNat_umod, toNat_iv ha (by linarith), toNat_iv hb (by linarith), hd,
    toNat_iv (by positivity) (by push_cast; omega)]
  simp only [Int.toNat_natCast]

theorem toInt_iv' {w : ℕ} (hw : 0 < w) {x : ℤ} (h1 : -(2 ^ (w - 1) : ℤ) ≤ x) (h2 : x < 2 ^ (w - 1)) :
    (iv w x).toInt = x := by
  rcases w with _ | w
  · omega
  · apply toInt_iv
    · simp only [Nat.add_sub_cancel] at h1; rw [pow_succ]; linarith
    · simp only [Nat.add_sub_cancel] at h2; rw [pow_succ]; linarith

def zsl : HS → ZS → ZS
  | .skip, Z => Z
  | .setc x k, Z => Z.setv x k
  | .mov x y, Z => Z.setv x (Z.v y)
  | .add x y z, Z => Z.setv x (Z.v y + Z.v z)
  | .sub x y z, Z => Z.setv x (Z.v y - Z.v z)
  | .mul x y z, Z => Z.setv x (Z.v y * Z.v z)
  | .udiv x y z, Z => Z.setv x (Z.v y / Z.v z)
  | .umod x y z, Z => Z.setv x (Z.v y % Z.v z)
  | .aget x t i, Z => Z.setv x (Z.a t (Z.v i).toNat)
  | .aset t i y, Z => Z.seta t (Z.v i).toNat (Z.v y)
  | .eget x p, Z => Z.setv x (Z.e (Z.v p).toNat)
  | .eset p y, Z => Z.sete (Z.v p).toNat (Z.v y)
  | .seq a b, Z => zsl b (zsl a Z)
  | .ite c a b, Z => if Z.v c < 0 then zsl a Z else zsl b Z
  | _, Z => Z

def zok (w : ℕ) : HS → ZS → Prop
  | .skip, _ => True
  | .setc _ _, _ => True
  | .mov _ _, _ => True
  | .add _ _ _, _ => True
  | .sub _ _ _, _ => True
  | .mul _ _ _, _ => True
  | .udiv _ y z, Z => 0 ≤ Z.v y ∧ Z.v y < 2 ^ (w - 1) ∧ 0 ≤ Z.v z ∧ Z.v z < 2 ^ (w - 1)
  | .umod _ y z, Z => 0 ≤ Z.v y ∧ Z.v y < 2 ^ (w - 1) ∧ 0 ≤ Z.v z ∧ Z.v z < 2 ^ (w - 1)
  | .aget _ _ i, Z => 0 ≤ Z.v i ∧ Z.v i < 2 ^ (w - 1) ∧ Win w (Z.v i).toNat
  | .aset _ i _, Z => 0 ≤ Z.v i ∧ Z.v i < 2 ^ (w - 1) ∧ Win w (Z.v i).toNat
  | .eget _ p, Z => 0 ≤ Z.v p ∧ Z.v p < 2 ^ (w - 1)
  | .eset p _, Z => 0 ≤ Z.v p ∧ Z.v p < 2 ^ (w - 1)
  | .seq a b, Z => zok w a Z ∧ zok w b (zsl a Z)
  | .ite c a b, Z => (iv w (Z.v c)).toInt = Z.v c ∧
      (if Z.v c < 0 then zok w a Z else zok w b Z)
  | _, _ => False

def zcost : HS → ℕ
  | .skip => 0
  | .setc _ k => cC k
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .udiv _ _ _ => 1
  | .umod _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => zcost a + zcost b
  | .ite _ a b => max (zcost a) (zcost b) + 5
  | _ => 0

section
variable {E : Env} {w : ℕ}

theorem zsl_exec (s : HS) : ∀ (Z : ZS), zok w s Z → ∀ c,
    ∃ t, t ≤ zcost s ∧ HExec E s (Z.emb w) c t ((zsl s Z).emb w) c := by
  induction s with
  | skip => intro Z _ c; exact ⟨0, le_rfl, HExec.skip _ _⟩
  | setc x k => intro Z _ c; exact ⟨_, le_rfl, by rw [zsl, ZS.emb_setv]; exact HExec.setc _ _ _ _⟩
  | mov x y => intro Z _ c; exact ⟨_, le_rfl, by rw [zsl, ZS.emb_setv]; exact HExec.mov _ _ _ _⟩
  | add x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_add]; exact HExec.add _ _ _ _ _
  | sub x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_sub]; exact HExec.sub _ _ _ _ _
  | mul x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_mul]; exact HExec.mul _ _ _ _ _
  | udiv x y z =>
    intro Z h c; obtain ⟨h1, h2, h3, h4⟩ := h; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, ← iv_udiv h1 h2 h3 h4]; exact HExec.udiv _ _ _ _ _
  | umod x y z =>
    intro Z h c; obtain ⟨h1, h2, h3, h4⟩ := h; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, ← iv_umod h1 h2 h3 h4]; exact HExec.umod _ _ _ _ _
  | aget x t i =>
    intro Z h c; obtain ⟨h1, h2, h3⟩ := h
    have hi : ((Z.emb w).v i).toInt = Z.v i := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.aget (E := E) x t i (Z.emb w) c (by rw [hi]; exact h1)
      (by unfold St.nat; rw [hi]; exact h3)
    rw [zsl, ZS.emb_setv]; unfold St.nat at this; rw [hi] at this; exact this
  | aset t i y =>
    intro Z h c; obtain ⟨h1, h2, h3⟩ := h
    have hi : ((Z.emb w).v i).toInt = Z.v i := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.aset (E := E) t i y (Z.emb w) c (by rw [hi]; exact h1)
      (by unfold St.nat; rw [hi]; exact h3)
    rw [zsl, ZS.emb_seta]; unfold St.nat at this; rw [hi] at this; exact this
  | eget x p =>
    intro Z h c; obtain ⟨h1, h2⟩ := h
    have hi : ((Z.emb w).v p).toInt = Z.v p := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.eget (E := E) x p (Z.emb w) c (by rw [hi]; exact h1)
    rw [zsl, ZS.emb_setv]; unfold St.nat at this; rw [hi] at this; exact this
  | eset p y =>
    intro Z h c; obtain ⟨h1, h2⟩ := h
    have hi : ((Z.emb w).v p).toInt = Z.v p := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.eset (E := E) p y (Z.emb w) c (by rw [hi]; exact h1)
    rw [zsl, ZS.emb_sete]; unfold St.nat at this; rw [hi] at this; exact this
  | coin => intro Z h; exact h.elim
  | orc => intro Z h; exact h.elim
  | loop => intro Z h; exact h.elim
  | seq a b iha ihb =>
    intro Z h c
    obtain ⟨t1, ht1, E1⟩ := iha Z h.1 c
    obtain ⟨t2, ht2, E2⟩ := ihb _ h.2 c
    exact ⟨t1 + t2, by simp only [zcost]; omega, HExec.seq _ _ _ _ _ _ _ _ _ _ E1 E2⟩
  | ite x a b iha ihb =>
    intro Z h c
    obtain ⟨hx, h3⟩ := h
    by_cases hc : Z.v x < 0
    · rw [if_pos hc] at h3
      obtain ⟨t, ht, E1⟩ := iha Z h3 c
      refine ⟨t + 1, by simp only [zcost]; omega, ?_⟩
      rw [zsl, if_pos hc]
      exact HExec.iteT _ _ _ _ _ _ _ _ (by show (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1
    · rw [if_neg hc] at h3
      obtain ⟨t, ht, E1⟩ := ihb Z h3 c
      refine ⟨t + 5, by simp only [zcost]; omega, ?_⟩
      rw [zsl, if_neg hc]
      exact HExec.iteF _ _ _ _ _ _ _ _ (by show ¬ (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1

@[simp] theorem zsl_seq (a b : HS) (Z : ZS) : zsl (.seq a b) Z = zsl b (zsl a Z) := rfl
@[simp] theorem zok_seq (a b : HS) (Z : ZS) :
    zok w (.seq a b) Z ↔ zok w a Z ∧ zok w b (zsl a Z) := Iff.rfl
@[simp] theorem zcost_seq (a b : HS) : zcost (.seq a b) = zcost a + zcost b := rfl

/-- Integer view of a host state. -/
def toZ (A : St w) : ZS := ⟨fun x => (A.v x).toInt, fun t k => (A.a t k).toInt, fun n => (A.e n).toInt⟩

@[simp] theorem toZ_v (A : St w) (x : Fin NV) : (toZ A).v x = (A.v x).toInt := rfl
@[simp] theorem toZ_a (A : St w) (t : Fin NA) (k : ℕ) : (toZ A).a t k = (A.a t k).toInt := rfl

theorem toZ_emb (A : St w) : (toZ A).emb w = A := by
  cases A; simp only [toZ, ZS.emb, iv_toInt]

/-- Straight-line code run on a host state, through its integer view. -/
theorem zrun (s : HS) (A : St w) (h : zok w s (toZ A)) (c : ℕ) :
    Runs E s A c (zcost s) (fun A' c' => A' = (zsl s (toZ A)).emb w ∧ c' = c) := by
  obtain ⟨t, ht, E1⟩ := zsl_exec (E := E) s (toZ A) h c
  rw [toZ_emb] at E1
  exact ⟨t, _, c, E1, ⟨rfl, rfl⟩, ht⟩

@[simp] theorem emb_v (Z : ZS) (x : Fin NV) : (Z.emb w).v x = iv w (Z.v x) := rfl
@[simp] theorem emb_a (Z : ZS) (t : Fin NA) (k : ℕ) : (Z.emb w).a t k = iv w (Z.a t k) := rfl
@[simp] theorem emb_e (Z : ZS) (n : ℕ) : (Z.emb w).e n = iv w (Z.e n) := rfl

end

/-! ## Residue -/

def seqs' : List HS → HS
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs' r)

def resHS (o a p t : Fin NV) : HS :=
  .ite a (seqs [.setc t 0, .sub t t a, .umod t t p, .sub t p t, .umod o t p, .setc t 0])
    (seqs [.umod o a p, .setc t 0])

theorem emod_neg_formula (a p : ℤ) (hp : 0 < p) : (p - (-a) % p) % p = a % p := by
  have h := Int.emod_add_mul_ediv (-a) p
  have : p - (-a) % p = a + p * (1 + (-a) / p) := by linarith
  rw [this, Int.add_mul_emod_self_left]

theorem ZS.ext' {Z Z' : ZS} (hv : ∀ x, Z.v x = Z'.v x) (ha : ∀ t k, Z.a t k = Z'.a t k)
    (he : ∀ n, Z.e n = Z'.e n) : Z = Z' := by
  cases Z; cases Z'; simp only [ZS.mk.injEq]
  exact ⟨funext hv, funext fun t => funext (ha t), funext he⟩

theorem zsl_res (o a p t : Fin NV) (hot : o ≠ t) (hoa : o ≠ a) (hop : o ≠ p) (hta : t ≠ a)
    (htp : t ≠ p) (Z : ZS) (hp : 0 < Z.v p) :
    zsl (resHS o a p t) Z = (Z.setv o (Z.v a % Z.v p)).setv t 0 := by
  unfold resHS
  by_cases ha : Z.v a < 0
  · rw [zsl, if_pos ha]
    have key := emod_neg_formula (Z.v a) _ hp
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all
  · rw [zsl, if_neg ha]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all

theorem zok_res {w : ℕ} (hw : 0 < w) (o a p t : Fin NV) (hot : o ≠ t) (hoa : o ≠ a) (hop : o ≠ p)
    (hta : t ≠ a) (htp : t ≠ p) (Z : ZS) (ha1 : -(2 ^ (w - 1) : ℤ) < Z.v a)
    (ha2 : Z.v a < 2 ^ (w - 1)) (hp : 0 < Z.v p) (hp2 : Z.v p < 2 ^ (w - 1)) :
    zok w (resHS o a p t) Z := by
  unfold resHS
  refine ⟨toInt_iv' hw (by linarith) ha2, ?_⟩
  have m0 := Int.emod_nonneg (-Z.v a) hp.ne'
  have m1 := Int.emod_lt_of_pos (-Z.v a) hp
  have m2 := Int.emod_nonneg (Z.v p - (-Z.v a) % Z.v p) hp.ne'
  split_ifs with ha
  · simp [seqs, zok, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm, hop.symm, hta.symm,
      htp.symm]
    omega
  · simp [seqs, zok, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm, hop.symm, hta.symm,
      htp.symm]
    omega

theorem zcost_res (o a p t : Fin NV) : zcost (resHS o a p t) ≤ 30 := by
  simp [resHS, seqs, zcost, cC_0]

/-! ## Write sets and frames -/

def wvS : HS → Fin NV → Bool
  | .setc x _, y => decide (x = y)
  | .mov x _, y => decide (x = y)
  | .add x _ _, y => decide (x = y)
  | .sub x _ _, y => decide (x = y)
  | .mul x _ _, y => decide (x = y)
  | .udiv x _ _, y => decide (x = y)
  | .umod x _ _, y => decide (x = y)
  | .aget x _ _, y => decide (x = y)
  | .eget x _, y => decide (x = y)
  | .coin x _, y => decide (x = y)
  | .orc x _, y => decide (x = y)
  | .seq a b, y => wvS a y || wvS b y
  | .ite _ a b, y => wvS a y || wvS b y
  | .loop _ b, y => wvS b y
  | _, _ => false

def waS : HS → Fin NA → Bool
  | .aset t _ _, u => decide (t = u)
  | .seq a b, u => waS a u || waS b u
  | .ite _ a b, u => waS a u || waS b u
  | .loop _ b, u => waS b u
  | _, _ => false

def weS : HS → Bool
  | .eset _ _ => true
  | .seq a b => weS a || weS b
  | .ite _ a b => weS a || weS b
  | .loop _ b => weS b
  | _ => false

section
variable {E : Env} {w : ℕ}

def Fr (s : HS) (A A' : St w) : Prop :=
  (∀ y, wvS s y = false → A'.v y = A.v y) ∧ (∀ u, waS s u = false → A'.a u = A.a u) ∧
    (weS s = false → A'.e = A.e)

theorem setv_fr {x y : Fin NV} (h : decide (x = y) = false) (A : St w) (u : BitVec w) :
    (A.setv x u).v y = A.v y := by
  simp only [decide_eq_false_iff_not] at h
  simp [St.setv_v, Ne.symm h]

theorem HExec.frame {s : HS} {A A' : St w} {c t c' : ℕ} (h : HExec E s A c t A' c') :
    Fr s A A' := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | setc x k A c => exact ⟨fun y hy => setv_fr hy A _, fun _ _ => rfl, fun _ => rfl⟩
  | mov x y A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | add x y z A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | sub x y z A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | mul x y z A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | udiv x y z A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | umod x y z A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | aget x t i A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | aset t i y A c =>
    refine ⟨fun _ _ => rfl, fun u hu => ?_, fun _ => rfl⟩
    simp only [waS, decide_eq_false_iff_not] at hu
    funext l; simp [St.seta_a, Ne.symm hu]
  | eget x p A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | eset p y A c => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => by simp [weS] at h⟩
  | coin x y A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | orc x y A c => exact ⟨fun z hz => setv_fr hz A _, fun _ _ => rfl, fun _ => rfl⟩
  | seq a b A c A1 c1 A2 c2 t1 t2 _ _ ih1 ih2 =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · simp only [wvS, Bool.or_eq_false_iff] at hy; rw [ih2.1 y hy.2, ih1.1 y hy.1]
    · simp only [waS, Bool.or_eq_false_iff] at hu; rw [ih2.2.1 u hu.2, ih1.2.1 u hu.1]
    · simp only [weS, Bool.or_eq_false_iff] at he; rw [ih2.2.2 he.2, ih1.2.2 he.1]
  | iteT x a b A c A' c' t _ _ ih =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · simp only [wvS, Bool.or_eq_false_iff] at hy; exact ih.1 y hy.1
    · simp only [waS, Bool.or_eq_false_iff] at hu; exact ih.2.1 u hu.1
    · simp only [weS, Bool.or_eq_false_iff] at he; exact ih.2.2 he.1
  | iteF x a b A c A' c' t _ _ ih =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · simp only [wvS, Bool.or_eq_false_iff] at hy; exact ih.1 y hy.2
    · simp only [waS, Bool.or_eq_false_iff] at hu; exact ih.2.1 u hu.2
    · simp only [weS, Bool.or_eq_false_iff] at he; exact ih.2.2 he.2
  | loopF x body A c _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | loopT x body A c A1 c1 A2 c2 t1 t2 _ _ _ ih1 ih2 =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · rw [ih2.1 y hy, ih1.1 y hy]
    · rw [ih2.2.1 u hu, ih1.2.1 u hu]
    · rw [ih2.2.2 he, ih1.2.2 he]

theorem Runs.frame {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) : Runs E s A c k (fun A' c' => P A' c' ∧ Fr s A A') := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t, A', c', E1, ⟨p, HExec.frame E1⟩, ht⟩

/-- Persistent part kept: variables `< 16` other than `vFAIL`, arrays `< 7`, external memory. -/
def PFr (A A' : St w) : Prop :=
  (∀ x : Fin NV, x.val < 16 → x ≠ vFAIL → A'.v x = A.v x) ∧
    (∀ t : Fin NA, t.val < 7 → A'.a t = A.a t) ∧ A'.e = A.e

def Safe (s : HS) : Prop :=
  (∀ x : Fin NV, x.val < 16 → x ≠ vFAIL → wvS s x = false) ∧
    (∀ t : Fin NA, t.val < 7 → waS s t = false) ∧ weS s = false

instance (s : HS) : Decidable (Safe s) := by unfold Safe; infer_instance

theorem PFr.refl (A : St w) : PFr A A := ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem PFr.trans {A B C : St w} (h1 : PFr A B) (h2 : PFr B C) : PFr A C :=
  ⟨fun x a b => (h2.1 x a b).trans (h1.1 x a b), fun t a => (h2.2.1 t a).trans (h1.2.1 t a),
    h2.2.2.trans h1.2.2⟩

theorem Fr.pfr {s : HS} (hs : Safe s) {A A' : St w} (h : Fr s A A') : PFr A A' :=
  ⟨fun x a b => h.1 x (hs.1 x a b), fun t a => h.2.1 t (hs.2.1 t a), h.2.2 hs.2.2⟩

theorem S_pr_frame (X : PCtx) {A A' : St X.w} (h : X.S_pr A) (hf : PFr A A') : X.S_pr A' := by
  obtain ⟨hv, ha, -⟩ := hf
  have V : ∀ x : Fin NV, x.val < 16 → x ≠ vFAIL → ∀ z, VI A x z → VI A' x z :=
    fun x h1 h2 z hz => by unfold VI at *; rw [hv x h1 h2]; exact hz
  have AL : ∀ t : Fin NA, t.val < 7 → ∀ off l, ALo A t off l → ALo A' t off l :=
    fun t h1 off l hl => by unfold ALo at *; rw [ha t h1]; exact hl
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, h16⟩,
    h17, h18, h19⟩, h20, h21⟩ := h
  refine ⟨⟨⟨⟨⟨V _ (by decide) (by decide) _ h1, V _ (by decide) (by decide) _ h2,
    AL _ (by decide) _ _ h3, AL _ (by decide) _ _ h4, V _ (by decide) (by decide) _ h5⟩,
    V _ (by decide) (by decide) _ h6, V _ (by decide) (by decide) _ h7,
    V _ (by decide) (by decide) _ h8, V _ (by decide) (by decide) _ h9,
    V _ (by decide) (by decide) _ h10, V _ (by decide) (by decide) _ h11,
    V _ (by decide) (by decide) _ h12, V _ (by decide) (by decide) _ h13,
    V _ (by decide) (by decide) _ h14, V _ (by decide) (by decide) _ h15⟩,
    AL _ (by decide) _ _ h16⟩, AL _ (by decide) _ _ h17, AL _ (by decide) _ _ h18, ?_⟩,
    V _ (by decide) (by decide) _ h20, AL _ (by decide) _ _ h21⟩
  intro ia ib hia hib
  rw [ha aMK (by decide)]; exact h19 ia ib hia hib

theorem ExtInit_frame (X : PCtx) {A A' : St X.w} (h : X.ExtInit A) (hf : PFr A A') :
    X.ExtInit A' := by
  intro m; rw [hf.2.2]; exact h m

theorem Win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : (k : ℕ) < 2 ^ (w - 1) := by omega
  exact_mod_cast this

end

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps swapL sampleR labelOf vecS primesIn primeS
  retry seqOpt iroot rootP)

/-! ## Samplers -/

lemma run_map {α β : Type} (f : α → β) (s : Sampler α) (ω : Coins) (c : ℕ) :
    (s.map f).run ω c = (f (s.run ω c).1, (s.run ω c).2) := by
  unfold Sampler.map; rw [Sampler.run_bind]; rfl

lemma fy_snd (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ), ((fySteps k l t).run ω c).2 = c + k
  | 0, l, t, c => rfl
  | k + 1, l, t, c => by
    show ((fySteps k _ (t + 1)).run ω (c + 1)).2 = _
    rw [fy_snd ω k]; omega

lemma fy_step (ω : Coins) (k : ℕ) (l : List ℤ) (t c : ℕ) :
    (fySteps (k + 1) l t).run ω c =
      (fySteps k (swapL l t (t + draw (ω c) (l.length - t))) (t + 1)).run ω (c + 1) := rfl

lemma swapL_length (l : List ℤ) (i j : ℕ) : (swapL l i j).length = l.length := by
  simp [swapL]

lemma fy_len (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ),
    ((fySteps k l t).run ω c).1.length = l.length
  | 0, l, t, c => rfl
  | k + 1, l, t, c => by rw [fy_step, fy_len ω k, swapL_length]

lemma swapL_perm (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (swapL l i j).Perm l := by
  rw [List.perm_iff_count]
  intro b
  unfold swapL
  have e1 : l.getD j 0 = l[j] := by simp [List.getD_eq_getElem?_getD, hj]
  have e2 : l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [e1, e2]
  set l1 := l.set i l[j] with hl1d
  have hl1j : j < l1.length := by simp [hl1d, hj]
  rw [List.count_set hl1j]
  have hget : l1[j]'hl1j = l[j] := by
    simp only [hl1d]
    rw [List.getElem_set]; split_ifs with h
    · subst h; rfl
    · rfl
  have hc : List.count b l1 = l.count b - (if l[i] == b then 1 else 0) + (if l[j] == b then 1 else 0) := by
    rw [hl1d]; exact List.count_set hi
  rw [hget, hc]
  have c1 : (if l[i] == b then 1 else 0) ≤ l.count b := by
    split_ifs with h
    · simp only [beq_iff_eq] at h; subst h
      exact List.count_pos_iff.mpr (List.getElem_mem hi)
    · omega
  omega

lemma swapL_self_out (l : List ℤ) (t : ℕ) (ht : l.length ≤ t) : swapL l t t = l := by
  unfold swapL
  rw [List.set_eq_of_length_le ht, List.set_eq_of_length_le ht]

lemma fy_perm (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ), ((fySteps k l t).run ω c).1.Perm l
  | 0, l, t, c => List.Perm.refl _
  | k + 1, l, t, c => by
    rw [fy_step]
    refine (fy_perm ω k _ _ _).trans ?_
    by_cases ht : t < l.length
    · have := draw_lt (ω c) (M := l.length - t) (by omega)
      exact swapL_perm l _ _ ht (by omega)
    · have h0 : l.length - t = 0 := by omega
      rw [h0, show draw (ω c) 0 = 0 by unfold draw; simp, Nat.add_zero,
        swapL_self_out l t (by omega)]

/-- Forward iteration of a sampler (`vecS` as a list). -/
noncomputable def vrun {β : Type} (s : Sampler β) (ω : Coins) : ℕ → ℕ → List β × ℕ
  | 0, c => ([], c)
  | k + 1, c => ((s.run ω c).1 :: (vrun s ω k (s.run ω c).2).1, (vrun s ω k (s.run ω c).2).2)

lemma vrun_len {β : Type} (s : Sampler β) (ω : Coins) : ∀ k c, (vrun s ω k c).1.length = k
  | 0, c => rfl
  | k + 1, c => by simp [vrun, vrun_len s ω k]

lemma vecS_run {β : Type} (s : Sampler β) (ω : Coins) (d : β) : ∀ (K c : ℕ),
    ((vecS K s).run ω c).2 = (vrun s ω K c).2 ∧
      ∀ i : Fin K, ((vecS K s).run ω c).1 i = (vrun s ω K c).1.getD i d
  | 0, c => ⟨rfl, fun i => i.elim0⟩
  | K + 1, c => by
    obtain ⟨h1, h2⟩ := vecS_run s ω d K (s.run ω c).2
    unfold RecoveryStorage3SUM.Variant.vecS
    rw [Sampler.run_bind, run_map]
    refine ⟨h1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [vrun]
    · simp only [Fin.cons_succ, vrun, Fin.val_succ, List.getD_cons_succ]; exact h2 j

/-- `seqOpt` as a loop with an accumulator. -/
noncomputable def goL {β : Type} (s : Sampler (Option β)) (ω : Coins) :
    ℕ → List β → ℕ → Option (List β) × ℕ
  | 0, acc, c => (some acc, c)
  | m + 1, acc, c => match (s.run ω c).1 with
    | none => (none, (s.run ω c).2)
    | some x => goL s ω m (acc ++ [x]) (s.run ω c).2

lemma goL_succ_none {β : Type} (s : Sampler (Option β)) (ω : Coins) (m : ℕ) (acc : List β)
    (c : ℕ) (h : (s.run ω c).1 = none) : goL s ω (m + 1) acc c = (none, (s.run ω c).2) := by
  simp only [goL, h]

lemma goL_succ_some {β : Type} (s : Sampler (Option β)) (ω : Coins) (m : ℕ) (acc : List β)
    (c : ℕ) (x : β) (h : (s.run ω c).1 = some x) :
    goL s ω (m + 1) acc c = goL s ω m (acc ++ [x]) (s.run ω c).2 := by
  simp only [goL, h]

lemma seqOpt_goL {β : Type} (s : Sampler (Option β)) (ω : Coins) : ∀ (m : ℕ) (acc : List β) (c : ℕ),
    goL s ω m acc c = (((seqOpt m s).run ω c).1.map (fun f => acc ++ List.ofFn f),
      ((seqOpt m s).run ω c).2)
  | 0, acc, c => by simp [goL, RecoveryStorage3SUM.Variant.seqOpt, Sampler.run]
  | m + 1, acc, c => by
    unfold RecoveryStorage3SUM.Variant.seqOpt
    rw [Sampler.run_bind]
    rcases h : (s.run ω c).1 with _ | x
    · rw [goL_succ_none s ω m acc c h]; rfl
    · rw [goL_succ_some s ω m acc c x h, seqOpt_goL s ω m]
      simp only [run_map]
      refine Prod.ext ?_ rfl
      rcases ((seqOpt m s).run ω (s.run ω c).2).1 with _ | f
      · rfl
      · simp [List.ofFn_succ]

lemma retry_ok {β : Type} (s : Sampler β) (ok : β → Prop) (m : ℕ) (ω : Coins) (c : ℕ)
    (h : ok (s.run ω c).1) :
    (retry s ok (m + 1)).run ω c = (some (s.run ω c).1, (s.run ω c).2) := by
  unfold RecoveryStorage3SUM.Variant.retry
  rw [Sampler.run_bind, if_pos h]; rfl

lemma retry_nok {β : Type} (s : Sampler β) (ok : β → Prop) (m : ℕ) (ω : Coins) (c : ℕ)
    (h : ¬ ok (s.run ω c).1) :
    (retry s ok (m + 1)).run ω c = (retry s ok m).run ω (s.run ω c).2 := by
  rw [RecoveryStorage3SUM.Variant.retry.eq_2, Sampler.run_bind, if_neg h]

lemma retry_zero {β : Type} (s : Sampler β) (ok : β → Prop) (ω : Coins) (c : ℕ) :
    (retry s ok 0).run ω c = (none, c) := by
  unfold RecoveryStorage3SUM.Variant.retry; rfl

lemma partL_run (n L : ℕ) (ω : Coins) (c : ℕ) :
    (partL n L).run ω c = ((((fySteps n (idxL n) 0).run ω c).1,
      ((fySteps L (idxL L) 0).run ω ((fySteps n (idxL n) 0).run ω c).2).1),
      ((fySteps L (idxL L) 0).run ω ((fySteps n (idxL n) 0).run ω c).2).2) := by
  unfold partL; rw [Sampler.run_bind, run_map]

lemma attemptL_run (n Rp K L : ℕ) (ω : Coins) (c : ℕ) :
    (attemptL n Rp K L).run ω c = (((primesIn Rp).getD (draw (ω c) (primesIn Rp).length) 0,
      ((vecS K (partL n L)).run ω (c + 1)).1), ((vecS K (partL n L)).run ω (c + 1)).2) := by
  unfold attemptL; rw [Sampler.run_bind]
  simp only [primeS, Sampler.run]
  rw [run_map]

/-! ## Numeric bounds -/

lemma lg_le (n : ℕ) : lg n ≤ n + 2 := by
  unfold lg; have := Nat.log_lt_self 2 (x := n + 2) (by omega); omega

lemma lg_ge (n : ℕ) : 2 ≤ lg n := by
  unfold lg; have := Nat.log_pos (b := 2) (n := n + 2) (by norm_num) (by omega); omega

lemma rootP_le {n u v m : ℕ} (hn : 1 ≤ n) (hv : 0 < v) (hu : u ≤ v * m) : rootP n u v ≤ n ^ m := by
  unfold rootP iroot
  have hs := Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (m := 0) (n := n ^ u)
    (Nat.zero_le _) (by simp [Nat.pos_iff_ne_zero.mp hv])
  have h2 : n ^ u ≤ (n ^ m) ^ v := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn (by rw [mul_comm]; exact hu)
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hv)).mp (hs.trans h2)

lemma rootP_pos {n u v : ℕ} (hn : 1 ≤ n) : 1 ≤ rootP n u v := by
  unfold rootP iroot
  exact Nat.le_findGreatest (Nat.one_le_pow _ _ hn) (by simp [Nat.one_le_pow _ _ hn])

section Cfg
variable (cfg : VCfg) (n : ℕ)

lemma tau_le (hn : 1 ≤ n) (hc : 0 < cfg.c) : cfg.tau n ≤ (n + 2) ^ 3 := by
  unfold RecoveryStorage3SUM.Variant.Cfg.tau
  have h1 : rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c) ≤ n ^ 1 := rootP_le hn (by omega) (by omega)
  have h2 : max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) ≤ n + 2 := by
    simp at h1; omega
  have h3 := lg_le n
  calc max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) * lg n ^ 2 ≤ (n + 2) * (n + 2) ^ 2 :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 2)
    _ = (n + 2) ^ 3 := by ring

lemma Rp_le (hn : 1 ≤ n) (hc : 0 < cfg.c) (ha : 2 * cfg.a ≤ cfg.c) : cfg.Rp n ≤ (n + 2) ^ 5 := by
  unfold RecoveryStorage3SUM.Variant.Cfg.Rp
  have h1 : rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) ≤ n ^ 2 := rootP_le hn (by omega) (by omega)
  have h2 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 := lg_le n
  calc rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) * lg n ^ 3 ≤ (n + 2) ^ 2 * (n + 2) ^ 3 :=
        Nat.mul_le_mul (h1.trans h2) (Nat.pow_le_pow_left h3 3)
    _ = (n + 2) ^ 5 := by ring

lemma Rp_ge (hn : 1 ≤ n) : 8 ≤ cfg.Rp n := by
  unfold RecoveryStorage3SUM.Variant.Cfg.Rp
  have h1 : 1 ≤ rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) := rootP_pos hn
  have h2 : 2 ^ 3 ≤ lg n ^ 3 := Nat.pow_le_pow_left (lg_ge n) 3
  calc 8 = 1 * 2 ^ 3 := by norm_num
    _ ≤ _ := Nat.mul_le_mul h1 h2

lemma L_le (hn : 1 ≤ n) (hc : 0 < cfg.c) : cfg.L n ≤ 6 * (n + 2) ^ 3 := by
  unfold RecoveryStorage3SUM.Variant.Cfg.L; have := tau_le cfg n hn hc; omega

/-- The constant of `bigI`. -/
abbrev CI : ℕ := cfg.cJ + cfg.cK + cfg.cA + 12

lemma J_le : cfg.J n ≤ CI cfg * (n + 2) := by
  unfold RecoveryStorage3SUM.Variant.Cfg.J
  exact Nat.mul_le_mul (by simp only [CI]; omega) (lg_le n)
lemma K_le : cfg.K n ≤ CI cfg * (n + 2) := by
  unfold RecoveryStorage3SUM.Variant.Cfg.K
  exact Nat.mul_le_mul (by simp only [CI]; omega) (lg_le n)
lemma NA_le : cfg.NA n ≤ CI cfg * (n + 2) := by
  unfold RecoveryStorage3SUM.Variant.Cfg.NA
  exact Nat.mul_le_mul (by simp only [CI]; omega) (lg_le n)

lemma theta_le : theta n ≤ 2 * (n + 2) ^ 4 := by
  unfold theta
  have h1 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : lg n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (lg_le n) 2
  calc 2 * n ^ 2 * lg n ^ 2 ≤ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
    _ = 2 * (n + 2) ^ 4 := by ring

lemma CI_ge : 12 ≤ CI cfg := by unfold CI; omega

/-- All host indices and counters of P6 are below `bigI`. -/
lemma bigI_facts (hn : 1 ≤ n) (hc : 0 < cfg.c) (ha : 2 * cfg.a ≤ cfg.c) :
    cfg.L n * (2 * cfg.Rp n) ≤ bigI cfg n ∧
    cfg.J n * cfg.K n * n ≤ bigI cfg n ∧
    cfg.J n * cfg.K n * cfg.L n ≤ bigI cfg n ∧
    n * n * (n * n) + 1 ≤ bigI cfg n ∧
    theta n ≤ bigI cfg n ∧ cfg.NA n + 1 ≤ bigI cfg n ∧ 2 * cfg.Rp n ≤ bigI cfg n := by
  have hL := L_le cfg n hn hc
  have hR := Rp_le cfg n hn hc ha
  have hJ := J_le cfg n
  have hK := K_le cfg n
  have hA := NA_le cfg n
  have hT := theta_le n
  have hC := CI_ge cfg
  set C := CI cfg
  set m := n + 2 with hm
  have hm2 : 2 ≤ m := by omega
  have hb : bigI cfg n = C ^ 4 * m ^ 10 := rfl
  have hC4 : 144 ≤ C ^ 2 := by nlinarith
  have hmp : ∀ a b : ℕ, a ≤ b → m ^ a ≤ m ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hCp : ∀ a b : ℕ, a ≤ b → C ^ a ≤ C ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have big : ∀ (k a : ℕ), k ≤ 144 → a ≤ 10 → k * m ^ a ≤ C ^ 4 * m ^ 10 := by
    intro k a hk ha'
    have : k ≤ C ^ 4 := by
      have := hCp 2 4 (by norm_num); nlinarith
    exact Nat.mul_le_mul this (hmp a 10 ha')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb]
    calc cfg.L n * (2 * cfg.Rp n) ≤ (6 * m ^ 3) * (2 * m ^ 5) := Nat.mul_le_mul hL (by omega)
      _ = 12 * m ^ 8 := by ring
      _ ≤ _ := big 12 8 (by norm_num) (by norm_num)
  · rw [hb]
    calc cfg.J n * cfg.K n * n ≤ (C * m) * (C * m) * m := Nat.mul_le_mul (Nat.mul_le_mul hJ hK) (by omega)
      _ = C ^ 2 * m ^ 3 := by ring
      _ ≤ C ^ 4 * m ^ 10 := Nat.mul_le_mul (hCp 2 4 (by norm_num)) (hmp 3 10 (by norm_num))
  · rw [hb]
    calc cfg.J n * cfg.K n * cfg.L n ≤ (C * m) * (C * m) * (6 * m ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul hJ hK) hL
      _ = 6 * (C ^ 2 * m ^ 5) := by ring
      _ ≤ C ^ 2 * (C ^ 2 * m ^ 5) := Nat.mul_le_mul (by omega) le_rfl
      _ = C ^ 4 * m ^ 5 := by ring
      _ ≤ C ^ 4 * m ^ 10 := Nat.mul_le_mul le_rfl (hmp 5 10 (by norm_num))
  · rw [hb]
    have h1 : n * n * (n * n) + 1 ≤ m ^ 4 := by
      have : n * n * (n * n) < m ^ 4 := by
        have h' : n < m := by omega
        have := Nat.pow_lt_pow_left h' (n := 4) (by norm_num)
        nlinarith
      omega
    exact h1.trans ((show m ^ 4 = 1 * m ^ 4 by ring) ▸ big 1 4 (by norm_num) (by norm_num))
  · rw [hb]; exact hT.trans (big 2 4 (by norm_num) (by norm_num))
  · rw [hb]
    have h1 : 1 ≤ C * m := by nlinarith
    have h2 : C * m * 2 ≤ C ^ 2 * m ^ 1 := by nlinarith
    have h3 : C ^ 2 * m ^ 1 ≤ C ^ 4 * m ^ 10 :=
      Nat.mul_le_mul (hCp 2 4 (by norm_num)) (hmp 1 10 (by norm_num))
    omega
  · rw [hb]; exact (show 2 * cfg.Rp n ≤ 2 * m ^ 5 by omega).trans (big 2 5 (by norm_num) (by norm_num))

end Cfg

lemma primesIn_ne (Rp : ℕ) (h : 2 ≤ Rp) : 0 < (primesIn Rp).length := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Rp - 1) (by omega)
  apply List.length_pos_of_mem (a := p)
  unfold primesIn
  rw [List.mem_filter, List.mem_range']
  refine ⟨⟨p - Rp, by omega, by omega⟩, by simpa using hp⟩

lemma primesIn_mem (Rp : ℕ) {p : ℕ} (h : p ∈ primesIn Rp) : Rp ≤ p ∧ p < 2 * Rp ∧ p.Prime := by
  unfold primesIn at h
  rw [List.mem_filter, List.mem_range'] at h
  obtain ⟨⟨i, hi, rfl⟩, hp⟩ := h
  exact ⟨by omega, by omega, by simpa using hp⟩

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (labelOf)

theorem idxL_eq (m : ℕ) : idxL m = (List.range m).map (fun i : ℕ => (i : ℤ)) := by
  unfold idxL; simp; induction (List.range m) <;> simp_all

lemma mem_idxL (m : ℕ) (x : ℤ) : x ∈ idxL m ↔ 0 ≤ x ∧ x < m := by
  rw [idxL_eq]; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x.toNat, by omega, by omega⟩

lemma idxL_length (m : ℕ) : (idxL m).length = m := by simp [idxL_eq]

lemma idxL_nodup (m : ℕ) : (idxL m).Nodup := by
  rw [idxL_eq]; exact (List.nodup_range).map (fun a b h => by exact_mod_cast h)

lemma idxL_getD (m t : ℕ) (ht : t < m) : (idxL m).getD t 0 = t := by
  rw [idxL_eq, List.getD_eq_getElem _ _ (by simpa using ht)]; simp

lemma residue_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h1 := Int.emod_nonneg x (show (p : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < p by omega)
  omega

lemma decode {a b i r p : ℕ} (hp : 0 < p) (hb : b < p) (hr : r < p)
    (h : a * p + b = i * p + r) : a = i ∧ b = r := by
  have h1 : (a * p + b) / p = a := by
    rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hb]; simp
  have h2 : (i * p + r) / p = i := by
    rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr]; simp
  have h3 : (a * p + b) % p = b := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have h4 : (i * p + r) % p = r := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [h] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

lemma sum_range_mul (f : ℕ → ℕ) (p : ℕ) : ∀ L : ℕ,
    ∑ x ∈ Finset.range (L * p), f x = ∑ i ∈ Finset.range L, ∑ r ∈ Finset.range p, f (i * p + r)
  | 0 => by simp
  | L + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul f p L, Finset.sum_range_succ]

lemma mem_part {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) (a : ℤ) :
    a ∈ part π i ↔ ∃ h : a ∈ A, π ⟨a, h⟩ = i := by
  unfold part
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, h1, rfl⟩; exact ⟨hx, h1⟩
  · rintro ⟨h, h1⟩; exact ⟨⟨a, h⟩, h1, rfl⟩

/-- Data of one load computation. -/
structure LD where
  as : List ℤ
  bso : List ℤ
  ι : List ℤ
  ρ : List ℤ
  R : Finset ℤ
  B : Finset ℤ
  n : ℕ
  L : ℕ
  p : ℕ

namespace LD
variable (D : LD)

def aQ (q : ℕ) : ℤ := D.as.getD (D.ι.getD (q / D.n) 0).toNat 0
def bQ (q : ℕ) : ℤ := D.bso.getD (q % D.n) 0
def unm (q : ℕ) : Prop := D.aQ q + D.bQ q ∉ markedSet D.R D.B
def labQ (q : ℕ) : ℕ := (D.ρ.getD (q / D.n % D.L) 0).toNat
def keyQ (q : ℕ) : ℕ := D.labQ q * D.p + residue D.p (D.aQ q + D.bQ q)
instance (q : ℕ) : Decidable (D.unm q) := by unfold unm; infer_instance

def cnt (q x : ℕ) : ℕ := ((Finset.range q).filter (fun q' => D.unm q' ∧ D.keyQ q' = x)).card

structure Ok : Prop where
  asl : D.as.length = D.n
  asn : D.as.Nodup
  bsol : D.bso.length = D.n
  bson : D.bso.Nodup
  bsoB : D.bso.toFinset = D.B
  ιp : D.ι.Perm (idxL D.n)
  ρp : D.ρ.Perm (idxL D.L)
  hL : 0 < D.L
  hp : 0 < D.p

variable {D}

lemma Ok.ιl (h : D.Ok) : D.ι.length = D.n := by rw [h.ιp.length_eq, idxL_length]

lemma Ok.ιmem (h : D.Ok) {t : ℕ} (ht : t < D.n) :
    0 ≤ D.ι.getD t 0 ∧ D.ι.getD t 0 < D.n := by
  have hm : D.ι.getD t 0 ∈ D.ι := by
    rw [List.getD_eq_getElem D.ι 0 (by rw [h.ιl]; exact ht)]; exact List.getElem_mem _
  exact (mem_idxL _ _).mp (h.ιp.subset hm)

lemma Ok.labQ_lt (h : D.Ok) (q : ℕ) : D.labQ q < D.L := by
  unfold labQ
  have hk : q / D.n % D.L < D.ρ.length := by
    rw [h.ρp.length_eq, idxL_length]; exact Nat.mod_lt _ h.hL
  have hm : D.ρ.getD (q / D.n % D.L) 0 ∈ D.ρ := by
    rw [List.getD_eq_getElem D.ρ 0 hk]; exact List.getElem_mem _
  have := (mem_idxL _ _).mp (h.ρp.subset hm)
  omega

lemma Ok.keyQ_lt (h : D.Ok) (q : ℕ) : D.keyQ q < D.L * D.p := by
  unfold keyQ
  have h1 := h.labQ_lt q
  have h2 := residue_lt h.hp (D.aQ q + D.bQ q)
  calc D.labQ q * D.p + residue D.p (D.aQ q + D.bQ q) < D.labQ q * D.p + D.p := by omega
    _ = (D.labQ q + 1) * D.p := by ring
    _ ≤ D.L * D.p := Nat.mul_le_mul_right _ h1

/-- `σ = valsOf as ι`. -/
abbrev σ : List ℤ := valsOf D.as D.ι

lemma Ok.σl (h : D.Ok) : D.σ.length = D.n := by simp [valsOf, h.ιl]

lemma Ok.σget (h : D.Ok) {t : ℕ} (ht : t < D.n) :
    D.σ[t]'(by rw [h.σl]; exact ht) = D.as.getD (D.ι.getD t 0).toNat 0 := by
  have ht' : t < D.ι.length := by rw [h.ιl]; exact ht
  simp only [valsOf, List.getElem_map]
  rw [List.getD_eq_getElem D.ι 0 ht']

lemma Ok.as_inj (h : D.Ok) {x y : ℤ} (hx : x ∈ D.ι) (hy : y ∈ D.ι)
    (he : D.as.getD x.toNat 0 = D.as.getD y.toNat 0) : x = y := by
  have hx' := (mem_idxL _ _).mp (h.ιp.subset hx)
  have hy' := (mem_idxL _ _).mp (h.ιp.subset hy)
  rw [List.getD_eq_getElem D.as 0 (by rw [h.asl]; omega),
    List.getD_eq_getElem D.as 0 (by rw [h.asl]; omega)] at he
  have := (h.asn.getElem_inj_iff).mp he
  omega

lemma Ok.σnodup (h : D.Ok) : D.σ.Nodup := by
  rw [show D.σ = D.ι.map (fun i => D.as.getD i.toNat 0) from rfl]
  exact (h.ιp.nodup_iff.mpr (idxL_nodup _)).map_on (fun x hx y hy he => h.as_inj hx hy he)

lemma Ok.aQ_eq (h : D.Ok) {q : ℕ} (hq : q < D.n * D.n) :
    D.aQ q = D.σ[q / D.n]'(by rw [h.σl]; exact Nat.div_lt_of_lt_mul hq) := by
  rw [h.σget (Nat.div_lt_of_lt_mul hq)]; rfl

lemma Ok.label (h : D.Ok) {q : ℕ} (hq : q < D.n * D.n) :
    (labelOf D.L h.hL D.σ D.ρ (D.aQ q)).val = D.labQ q := by
  unfold labelOf
  simp only
  rw [h.aQ_eq hq, h.σnodup.idxOf_getElem]
  exact Nat.mod_eq_of_lt (h.labQ_lt q)

lemma Ok.aQ_mem (h : D.Ok) {q : ℕ} (hq : q < D.n * D.n) : D.aQ q ∈ D.as.toFinset := by
  rw [List.mem_toFinset]
  unfold aQ
  have := h.ιmem (Nat.div_lt_of_lt_mul hq)
  rw [List.getD_eq_getElem D.as 0 (by rw [h.asl]; omega)]
  exact List.getElem_mem _

lemma Ok.bQ_mem (h : D.Ok) {q : ℕ} (hq : 0 < D.n) : D.bQ q ∈ D.B := by
  rw [← h.bsoB, List.mem_toFinset]
  unfold bQ
  rw [List.getD_eq_getElem D.bso 0 (by rw [h.bsol]; exact Nat.mod_lt _ hq)]
  exact List.getElem_mem _

lemma Ok.surj_a (h : D.Ok) {a : ℤ} (ha : a ∈ D.as) : ∃ t < D.n, D.as.getD (D.ι.getD t 0).toNat 0 = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hm : (i : ℤ) ∈ D.ι := h.ιp.symm.subset ((mem_idxL _ _).mpr ⟨by omega, by rw [← h.asl]; exact_mod_cast hi⟩)
  obtain ⟨t, ht, hte⟩ := List.getElem_of_mem hm
  refine ⟨t, by rw [← h.ιl]; exact ht, ?_⟩
  rw [List.getD_eq_getElem D.ι 0 ht, hte, List.getD_eq_getElem D.as 0 (by simpa using hi)]
  simp

lemma Ok.surj_b (h : D.Ok) {b : ℤ} (hb : b ∈ D.B) : ∃ ib < D.n, D.bso.getD ib 0 = b := by
  rw [← h.bsoB, List.mem_toFinset] at hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact ⟨i, by rw [← h.bsol]; exact hi, List.getD_eq_getElem D.bso 0 hi⟩

lemma Ok.cnt_eq_load (h : D.Ok) {i r : ℕ} (hi : i < D.L) (hr : r < D.p) :
    D.cnt (D.n * D.n) (i * D.p + r) =
      load D.B D.R D.p (fun a : D.as.toFinset => labelOf D.L h.hL D.σ D.ρ a.1) ⟨i, hi⟩ r := by
  unfold cnt load unmarkedClass
  apply Finset.card_nbij (fun q => (D.aQ q, D.bQ q))
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hq
    obtain ⟨hq, hu, hk⟩ := hq
    have hn : 0 < D.n := by
      rcases Nat.eq_zero_or_pos D.n with h0 | h0
      · rw [h0] at hq; simp at hq
      · exact h0
    obtain ⟨e1, e2⟩ := decode h.hp (residue_lt h.hp _) hr hk
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    refine ⟨⟨(mem_part _ _ _).mpr ⟨h.aQ_mem hq, Fin.ext ?_⟩, h.bQ_mem hn⟩, e2, hu⟩
    rw [h.label hq]; exact e1
  · intro q1 hq1 q2 hq2 he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hq1 hq2
    simp only [Prod.mk.injEq] at he
    have hn : 0 < D.n := by
      rcases Nat.eq_zero_or_pos D.n with h0 | h0
      · rw [h0] at hq1; simp at hq1
      · exact h0
    have ht : q1 / D.n = q2 / D.n := by
      have := he.1
      rw [h.aQ_eq hq1.1, h.aQ_eq hq2.1] at this
      exact (h.σnodup.getElem_inj_iff).mp this
    have hb : q1 % D.n = q2 % D.n := by
      have := he.2
      unfold bQ at this
      rw [List.getD_eq_getElem D.bso 0 (by rw [h.bsol]; exact Nat.mod_lt _ hn),
        List.getD_eq_getElem D.bso 0 (by rw [h.bsol]; exact Nat.mod_lt _ hn)] at this
      exact (h.bson.getElem_inj_iff).mp this
    rw [← Nat.div_add_mod q1 D.n, ← Nat.div_add_mod q2 D.n, ht, hb]
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hab
    obtain ⟨⟨ha, hb⟩, hres, hu⟩ := hab
    obtain ⟨hA, hlab⟩ := (mem_part _ _ _).mp ha
    obtain ⟨t, ht, hta⟩ := h.surj_a (List.mem_toFinset.mp hA)
    obtain ⟨ib, hib, hibb⟩ := h.surj_b hb
    have hq : t * D.n + ib < D.n * D.n := by nlinarith
    have hdiv : (t * D.n + ib) / D.n = t := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hib]; simp
    have hmod : (t * D.n + ib) % D.n = ib := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hib]
    have haQ : D.aQ (t * D.n + ib) = a := by unfold aQ; rw [hdiv]; exact hta
    have hbQ : D.bQ (t * D.n + ib) = b := by unfold bQ; rw [hmod]; exact hibb
    refine ⟨t * D.n + ib, ?_, by simp [haQ, hbQ]⟩
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨hq, by unfold unm; rw [haQ, hbQ]; exact hu, ?_⟩
    unfold keyQ
    rw [haQ, hbQ, hres, ← h.label hq, haQ]
    have := congrArg Fin.val hlab
    simp only at this
    rw [this]

lemma Ok.cnt_big (h : D.Ok) {x : ℕ} (hx : D.L * D.p ≤ x) : D.cnt (D.n * D.n) x = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q - ⟨-, hk⟩
  have := h.keyQ_lt q
  omega

/-- The host load sum equals the squared load of the partition. -/
theorem Ok.load_eq (h : D.Ok) {M : ℕ} (hM : D.L * D.p ≤ M) :
    ∑ x ∈ Finset.range M, D.cnt (D.n * D.n) x ^ 2 =
      squaredLoad D.B D.R D.p (fun a : D.as.toFinset => labelOf D.L h.hL D.σ D.ρ a.1) := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hM) (fun x _ hx => by
    rw [h.cnt_big (by simpa using hx)]; simp)]
  rw [sum_range_mul, squaredLoad]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ r ∈ Finset.range D.p, D.cnt (D.n * D.n) (i * D.p + r) ^ 2)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r hr => ?_))
  rw [h.cnt_eq_load i.2 (Finset.mem_range.mp hr)]

/-! ### Counting steps -/

lemma cnt_zero (x : ℕ) : D.cnt 0 x = 0 := by simp [cnt]

lemma cnt_succ (q x : ℕ) : D.cnt (q + 1) x = D.cnt q x + (if D.unm q ∧ D.keyQ q = x then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_le (q x : ℕ) : D.cnt q x ≤ q := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma cnt_sum_le (q M : ℕ) : ∑ x ∈ Finset.range M, D.cnt q x ≤ q := by
  have e : ∀ x, D.cnt q x = (((Finset.range q).filter D.unm).filter (fun i => D.keyQ i = x)).card := by
    intro x; unfold cnt; rw [Finset.filter_filter]
  simp only [e]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans (by simp))

lemma cnt_sq_le (q M : ℕ) : ∑ x ∈ Finset.range M, D.cnt q x ^ 2 ≤ q * q := by
  calc ∑ x ∈ Finset.range M, D.cnt q x ^ 2 ≤ ∑ x ∈ Finset.range M, q * D.cnt q x :=
        Finset.sum_le_sum (fun x _ => by rw [sq]; exact Nat.mul_le_mul_right _ (D.cnt_le q x))
    _ = q * ∑ x ∈ Finset.range M, D.cnt q x := by rw [Finset.mul_sum]
    _ ≤ q * q := Nat.mul_le_mul_left _ (D.cnt_sum_le q M)

lemma sum_sq_bump (f : ℕ → ℕ) (S : Finset ℕ) (k : ℕ) (hk : k ∈ S) :
    ∑ x ∈ S, (f x + if x = k then 1 else 0) ^ 2 = ∑ x ∈ S, f x ^ 2 + (2 * f k + 1) := by
  have : ∀ x, (f x + if x = k then 1 else 0) ^ 2 = f x ^ 2 + if x = k then 2 * f k + 1 else 0 := by
    intro x; split_ifs with h
    · subst h; ring
    · simp
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hk]

end LD

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps swapL)

variable {w : ℕ} {E : Env}

attribute [local simp] iv_toInt

lemma nv_ofNat' (a : ℕ) : BitVec.ofNat w a = iv w (a : ℤ) := by
  simp [iv, BitVec.ofInt_natCast]

lemma swapL_getD (l : List ℤ) (i j1 j2 : ℕ) (hi : i < l.length) (h1 : j1 < l.length)
    (h2 : j2 < l.length) : (swapL l j1 j2).getD i 0 =
      if i = j2 then l.getD j1 0 else if i = j1 then l.getD j2 0 else l.getD i 0 := by
  have hlen : (swapL l j1 j2).length = l.length := swapL_length l j1 j2
  rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact hi), List.getD_eq_getElem l 0 hi]
  simp only [swapL, List.getElem_set]
  by_cases a : i = j2 <;> by_cases b : i = j1 <;> simp_all [eq_comm]

/-- Fill `arr[B + i] := i` for `i < N`. -/
def initHS (arr : Fin NA) (vB vN' : Fin NV) : HS :=
  forLoop 36 vN' 37 38 (.seq (.add 39 vB 36) (.aset arr 39 36))

theorem initHS_runs (arr : Fin NA) (vB vN' : Fin NV)
    (hv : ∀ y : Fin NV, 36 ≤ y.val → y ≠ vB ∧ y ≠ vN')
    (A : St w) (c B N : ℕ) (hB : (A.v vB).toInt = B) (hN : (A.v vN').toInt = N)
    (hW : Win w (B + N)) :
    Runs E (initHS arr vB vN') A c (N * 40 + 12) (fun A' c' => c' = c ∧
      (∀ i < N, (A'.a arr (B + i)).toInt = i) ∧
      (∀ l, (l < B ∨ B + N ≤ l) → A'.a arr l = A.a arr l)) := by
  have hNw : (N : ℤ) < 2 ^ (w - 1) := Win_lt (hW.mono (by omega))
  have e36 := hv 36 (by decide); have e37 := hv 37 (by decide); have e38 := hv 38 (by decide)
  have e39 := hv 39 (by decide)
  let Inv : ℕ → St w → ℕ → Prop := fun k A' c' => c' = c ∧ (A'.v vB).toInt = B ∧
    (∀ i < k, (A'.a arr (B + i)).toInt = i) ∧ (∀ l, (l < B ∨ B + k ≤ l) → A'.a arr l = A.a arr l)
  have H := forLoop_runs (E := E) 36 vN' 37 38 e36.2 (by decide) (by decide) (fun h => e37.2 h.symm)
      (fun h => e38.2 h.symm) (by decide) (.seq (.add 39 vB 36) (.aset arr 39 36)) N 33 hNw Inv
      ?_ ?_ A c ⟨rfl, hB, fun i hi => absurd hi (by omega), fun l _ => rfl⟩ hN
  · exact H.mono (by omega) (fun A' c' h => ⟨h.1.1, h.1.2.2.1, h.1.2.2.2⟩)
  · rintro k A' c' x u hx ⟨h1, h2, h3, h4⟩
    have hxB : vB ≠ x := by
      rcases hx with rfl | rfl | rfl
      exacts [fun h => e36.1 h.symm, fun h => e37.1 h.symm, fun h => e38.1 h.symm]
    exact ⟨h1, by simp [St.setv_v, hxB, h2], h3, h4⟩
  · intro k hk A' c' ⟨h1, h2, h3, h4⟩ hi hone hn
    have hkw : (k : ℤ) < 2 ^ (w - 1) := by omega
    have hidx : ((B + k : ℕ) : ℤ) < 2 ^ (w - 1) := Win_lt (hW.mono (by omega))
    have hz : zok w (.seq (.add 39 vB 36) (.aset arr 39 36)) (toZ A') := by
      simp only [zok_seq, zok, zsl, ZS.setv_v, toZ_v, if_true, true_and]
      rw [h2, hi]
      refine ⟨by omega, by push_cast at hidx; omega, ?_⟩
      have : ((B : ℤ) + k).toNat = B + k := by omega
      rw [this]; exact hW.mono (by omega)
    refine (zrun _ A' hz c').mono (by simp [zcost]; have := cA_le arr; omega) ?_
    rintro A'' c'' ⟨rfl, rfl⟩
    have hbk : ((A'.v vB).toInt + (A'.v 36).toInt).toNat = B + k := by rw [h2, hi]; omega
    refine ⟨⟨h1, ?_, fun i hi' => ?_, fun l hl => ?_⟩, ?_, ?_, ?_⟩
    · simp [zsl, e39.1.symm]; exact h2
    · simp only [zsl, ZS.setv_v, ZS.setv_a, ZS.seta_a, toZ_v, toZ_a, emb_a, if_true, hbk]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
      · rw [if_neg (by omega), iv_toInt]; exact h3 i hlt
      · subst heq; rw [if_pos (by simp), hi]; exact toInt_iv_nat (by omega) hkw
    · simp only [zsl, ZS.setv_v, ZS.setv_a, ZS.seta_a, toZ_v, toZ_a, emb_a, if_true, hbk]
      rw [if_neg (by omega), iv_toInt]; exact h4 l (by omega)
    · simp [zsl]
    · simp [zsl, e36.2.symm, (hv 39 (by decide)).2.symm]
    · simp [zsl]

/-- `N` Fisher–Yates steps on the slice `arr[B ..< B + N]`. -/
def fyBody (arr : Fin NA) (vB vN' : Fin NV) : HS :=
  .seq (.sub 40 vN' 36) (.seq (.coin 41 40) (seqs [.add 39 vB 36,
    .add 42 39 41, .aget 43 arr 39, .aget 44 arr 42, .aset arr 39 44, .aset arr 42 43]))

def fyHS (arr : Fin NA) (vB vN' : Fin NV) : HS := forLoop 36 vN' 37 38 (fyBody arr vB vN')

theorem fyHS_runs (arr : Fin NA) (vB vN' : Fin NV)
    (hv : ∀ y : Fin NV, 36 ≤ y.val → y ≠ vB ∧ y ≠ vN')
    (A : St w) (c B N : ℕ) (l : List ℤ) (hB : (A.v vB).toInt = B) (hN : (A.v vN').toInt = N)
    (hW : Win w (B + N)) (hl : l.length = N)
    (hA : ∀ i < N, (A.a arr (B + i)).toInt = l.getD i 0) :
    Runs E (fyHS arr vB vN') A c (N * 140 + 12) (fun A' c' =>
      c' = ((fySteps N l 0).run E.ω c).2 ∧
      (∀ i < N, (A'.a arr (B + i)).toInt = ((fySteps N l 0).run E.ω c).1.getD i 0) ∧
      (∀ l', (l' < B ∨ B + N ≤ l') → A'.a arr l' = A.a arr l')) := by
  have hNw : (N : ℤ) < 2 ^ (w - 1) := Win_lt (hW.mono (by omega))
  have e36 := hv 36 (by decide); have e37 := hv 37 (by decide); have e38 := hv 38 (by decide)
  have e39 := hv 39 (by decide); have e40 := hv 40 (by decide); have e41 := hv 41 (by decide)
  have e42 := hv 42 (by decide); have e43 := hv 43 (by decide); have e44 := hv 44 (by decide)
  let Inv : ℕ → St w → ℕ → Prop := fun k A' c' => (A'.v vB).toInt = B ∧ ∃ lk : List ℤ,
    lk.length = N ∧ (∀ i < N, (A'.a arr (B + i)).toInt = lk.getD i 0) ∧
    (fySteps (N - k) lk k).run E.ω c' = (fySteps N l 0).run E.ω c ∧
    (∀ l', (l' < B ∨ B + N ≤ l') → A'.a arr l' = A.a arr l')
  have H := forLoop_runs (E := E) 36 vN' 37 38 e36.2 (by decide) (by decide)
      (fun h => e37.2 h.symm) (fun h => e38.2 h.symm) (by decide) (fyBody arr vB vN') N 133 hNw Inv
      ?_ ?_ A c ⟨hB, l, hl, hA, by simp, fun _ _ => rfl⟩ hN
  · refine H.mono (by omega) ?_
    rintro A' c' ⟨⟨h1, lk, hlk, h2, h3, h4⟩, -⟩
    simp only [Nat.sub_self] at h3
    have e : (fySteps 0 lk N).run E.ω c' = (lk, c') := rfl
    rw [e] at h3
    rw [← h3]
    exact ⟨rfl, h2, h4⟩
  · rintro k A' c' x u hx ⟨h1, h2⟩
    have hxB : vB ≠ x := by
      rcases hx with rfl | rfl | rfl
      exacts [fun h => e36.1 h.symm, fun h => e37.1 h.symm, fun h => e38.1 h.symm]
    exact ⟨by simp [St.setv_v, hxB, h1], h2⟩
  · intro k hk A1 c1 ⟨h1, lk, hlk, h2, h3, h4⟩ hi hone hn
    -- bound
    set A2 := A1.setv 40 (A1.v vN' - A1.v 36) with hA2
    have hb2 : (A2.v 40).toNat = N - k := by
      have : A2.v 40 = iv w ((N - k : ℕ) : ℤ) := by
        simp only [hA2, St.setv_v, if_true]
        rw [← iv_toInt (A1.v vN'), ← iv_toInt (A1.v 36), hn, hi, ← iv_sub]
        congr 1; push_cast [Nat.cast_sub hk.le]; ring
      rw [this, toNat_iv (by positivity)]
      · simp
      · have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
        omega
    set v := draw (E.ω c1) (N - k) with hvdef
    have hvlt : v < N - k := draw_lt _ (by omega)
    set A3 := A2.setv 41 (cval E c1 (A2.v 40)) with hA3
    have h41 : (A3.v 41).toInt = v := by
      simp only [hA3, St.setv_v, if_true, cval, hb2]
      rw [← hvdef, nv_ofNat']
      exact toInt_iv_nat (by positivity) (by omega)
    have hA3B : (A3.v vB).toInt = B := by
      simp [hA3, hA2, e41.1.symm, e40.1.symm, h1]
    have hA3i : (A3.v 36).toInt = k := by simp [hA3, hA2, hi]
    have hA3a : A3.a = A1.a := rfl
    have hidx1 : ((B + k : ℕ) : ℤ) < 2 ^ (w - 1) := Win_lt (hW.mono (by omega))
    have hidx2 : ((B + k + v : ℕ) : ℤ) < 2 ^ (w - 1) := Win_lt (hW.mono (by omega))
    have hz : zok w (seqs [.add 39 vB 36, .add 42 39 41, .aget 43 arr 39, .aget 44 arr 42,
        .aset arr 39 44, .aset arr 42 43]) (toZ A3) := by
      simp only [seqs, zok_seq, zok, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_v, toZ_v, true_and, and_true,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hA3B, hA3i, h41]
      have t1 : ((B : ℤ) + k).toNat = B + k := by omega
      have t2 : ((B : ℤ) + k + v).toNat = B + k + v := by omega
      push_cast at hidx1 hidx2
      rw [t1, t2]
      exact ⟨⟨by omega, hidx1, hW.mono (by omega)⟩, ⟨by omega, hidx2, hW.mono (by omega)⟩,
        ⟨by omega, hidx1, hW.mono (by omega)⟩, ⟨by omega, hidx2, hW.mono (by omega)⟩⟩
    unfold fyBody
    refine Runs.step' (HExec.sub 40 vN' 36 A1 c1) (Runs.step' (HExec.coin 41 40 A2 c1)
      ((zrun _ A3 hz (c1 + 1)).mono le_rfl ?_) le_rfl) (k := 133) ?_
    · rintro A4 c4 ⟨rfl, rfl⟩
      have t1 : ((B : ℤ) + k).toNat = B + k := by omega
      have t2 : ((B : ℤ) + k + v).toNat = B + k + v := by omega
      have hval : ∀ m, ((zsl (seqs [.add 39 vB 36, .add 42 39 41, .aget 43 arr 39, .aget 44 arr 42,
          .aset arr 39 44, .aset arr 42 43]) (toZ A3)).a arr m) =
          if m = B + k + v then (A1.a arr (B + k)).toInt else
            if m = B + k then (A1.a arr (B + k + v)).toInt else (A1.a arr m).toInt := by
        intro m
        simp only [seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_a, ZS.seta_v, toZ_v, toZ_a, true_and,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [hA3B, hA3i, h41, t1, t2, hA3a]
        all_goals (try (split_ifs <;> simp_all))
      have hvl : v < lk.length - k := by omega
      refine ⟨⟨?_, swapL lk k (k + v), by rw [swapL_length, hlk], fun i hi' => ?_, ?_,
        fun l' hl' => ?_⟩, ?_, ?_, ?_⟩
      · simp [zsl, seqs, e39.1.symm, e42.1.symm, e43.1.symm, e44.1.symm]; exact hA3B
      · simp only [emb_a, hval]
        rw [swapL_getD lk i k (k + v) (by omega) (by omega) (by omega)]
        by_cases q1 : i = k + v
        · rw [if_pos (by omega), if_pos q1, iv_toInt]; exact h2 k (by omega)
        · rw [if_neg (by omega), if_neg q1]
          by_cases q2 : i = k
          · rw [if_pos (by omega), if_pos q2, iv_toInt, show B + k + v = B + (k + v) by omega]
            exact h2 (k + v) (by omega)
          · rw [if_neg (by omega), if_neg q2, iv_toInt]; exact h2 i hi'
      · rw [← h3]
        have e1 : N - k = (N - (k + 1)) + 1 := by omega
        rw [e1, fy_step, hlk]
      · simp only [emb_a, hval]
        rw [if_neg (by omega), if_neg (by omega), iv_toInt]; exact h4 l' hl'
      · simp [zsl, seqs, hA3, hA2]
      · simp [zsl, seqs, hA3, hA2, e36.2.symm, e39.2.symm, e40.2.symm, e41.2.symm,
          e42.2.symm, e43.2.symm, e44.2.symm]
      · simp [zsl, seqs, hA3, hA2]
    · simp only [seqs, zcost, zcost_seq]; have := cA_le arr; omega

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR

variable {w : ℕ} {E : Env}

attribute [local simp] iv_toInt

def aCNT : Fin NA := 12

/-- Static data of one load pass. -/
structure PD where
  D : LD
  SB : ℕ
  RB : ℕ
  M : ℕ
  K0 : ℕ

def PD.Good (w : ℕ) (P : PD) : Prop :=
  P.D.Ok ∧ 16 ≤ w ∧ Win w P.K0 ∧ P.SB + P.D.n ≤ P.K0 ∧ P.RB + P.D.L ≤ P.K0 ∧
    P.D.n * P.D.n * (P.D.n * P.D.n) + 1 ≤ P.K0 ∧ P.D.L * P.D.p ≤ P.M ∧ P.M ≤ P.K0 ∧
    (∀ i < P.D.n, 4 * |P.D.as.getD i 0| < 2 ^ w) ∧ (∀ i < P.D.n, 4 * |P.D.bso.getD i 0| < 2 ^ w)

def PassCtx (P : PD) (A : St w) : Prop :=
  (A.v vN).toInt = P.D.n ∧ (A.v vL).toInt = P.D.L ∧ (A.v 28).toInt = P.D.p ∧
    (A.v 33).toInt = P.SB ∧ (A.v 34).toInt = P.RB ∧
    (∀ i < P.D.n, (A.a aAS i).toInt = P.D.as.getD i 0) ∧
    (∀ i < P.D.n, (A.a aBSO i).toInt = P.D.bso.getD i 0) ∧
    (∀ ia ib, ia < P.D.n → ib < P.D.n → (A.a aMK (ia * P.D.n + ib)).toInt =
      if P.D.as.getD ia 0 + P.D.bso.getD ib 0 ∈ markedSet P.D.R P.D.B then 1 else 0) ∧
    (∀ t < P.D.n, (A.a aSIG (P.SB + t)).toInt = P.D.ι.getD t 0) ∧
    (∀ t < P.D.L, (A.a aRHO (P.RB + t)).toInt = P.D.ρ.getD t 0)

/-- Agreement on variables `< k` other than `45`, and on arrays other than `CNT`. -/
def Agree (k : ℕ) (A A' : St w) : Prop :=
  (∀ y : Fin NV, y.val < k → y ≠ 45 → A'.v y = A.v y) ∧ (∀ u : Fin NA, u ≠ aCNT → A'.a u = A.a u)

lemma Agree.refl (k : ℕ) (A : St w) : Agree k A A := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
lemma Agree.trans {k : ℕ} {A B C : St w} (h1 : Agree k A B) (h2 : Agree k B C) : Agree k A C :=
  ⟨fun y a b => (h2.1 y a b).trans (h1.1 y a b), fun u a => (h2.2 u a).trans (h1.2 u a)⟩
lemma Agree.mono {k k' : ℕ} {A B : St w} (h : Agree k A B) (hk : k' ≤ k) : Agree k' A B :=
  ⟨fun y a b => h.1 y (by omega) b, h.2⟩

lemma Fr.agree {s : HS} {k : ℕ} (hs : ∀ y : Fin NV, y.val < k → y ≠ 45 → wvS s y = false)
    (ha : ∀ u : Fin NA, u ≠ aCNT → waS s u = false) {A A' : St w} (h : Fr s A A') : Agree k A A' :=
  ⟨fun y a b => h.1 y (hs y a b), fun u a => h.2.1 u (ha u a)⟩

lemma PassCtx.congr {P : PD} {A A' : St w} (h : PassCtx P A) (hA : Agree 46 A A') : PassCtx P A' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have V : ∀ y : Fin NV, y.val < 46 → y ≠ 45 → A'.v y = A.v y := hA.1
  have Ar : ∀ u : Fin NA, u ≠ aCNT → A'.a u = A.a u := hA.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [V vN (by decide) (by decide)]; exact h1
  · rw [V vL (by decide) (by decide)]; exact h2
  · rw [V 28 (by decide) (by decide)]; exact h3
  · rw [V 33 (by decide) (by decide)]; exact h4
  · rw [V 34 (by decide) (by decide)]; exact h5
  · rw [Ar aAS (by decide)]; exact h6
  · rw [Ar aBSO (by decide)]; exact h7
  · rw [Ar aMK (by decide)]; exact h8
  · rw [Ar aSIG (by decide)]; exact h9
  · rw [Ar aRHO (by decide)]; exact h10

/-! ## Code -/

def keyA : HS := seqs [.aget 57 aAS 49, .aget 58 aBSO 52, .add 57 57 58]
def keyB : HS := seqs [.mul 61 51 28, .add 61 61 59]
def keyHS : HS := .seq keyA (.seq (resHS 59 57 28 60) keyB)
def preI : HS := seqs [.mul 55 49 vN, .add 55 55 52, .aget 56 aMK 55, .sub 56 56 54]
def innerHS (body : HS) : HS := .seq preI (.ite 56 (.seq keyHS body) .skip)
def preO : HS := seqs [.add 49 33 46, .aget 49 aSIG 49, .umod 50 46 vL, .add 51 34 50,
  .aget 51 aRHO 51]
def passHS (body : HS) : HS := forLoop 46 vN 47 48 (.seq preO (forLoop 52 vN 53 54 (innerHS body)))

lemma keyHS_spec (Z : ZS) (hw : 16 ≤ w) (ia ib : ℕ) (h49 : Z.v 49 = ia) (h52 : Z.v 52 = ib)
    (hia : Win w ia) (hib : Win w ib)
    (hs1 : -(2 ^ (w - 1) : ℤ) < Z.a aAS ia + Z.a aBSO ib)
    (hs2 : Z.a aAS ia + Z.a aBSO ib < 2 ^ (w - 1))
    (hp : 0 < Z.v 28) (hp2 : Z.v 28 < 2 ^ (w - 1)) :
    zok w keyHS Z ∧
      (zsl keyHS Z).v 61 = Z.v 51 * Z.v 28 + (Z.a aAS ia + Z.a aBSO ib) % Z.v 28 ∧
      (zsl keyHS Z).a = Z.a := by
  have hia' := Win_lt hia
  have hib' := Win_lt hib
  set Z1 := zsl keyA Z with hZ1
  have hZ1v : ∀ y, Z1.v y = if y = 57 then Z.a aAS ia + Z.a aBSO ib else
      if y = 58 then Z.a aBSO ib else Z.v y := by
    intro y
    simp only [hZ1, keyA, seqs, zsl_seq, zsl, ZS.setv_v, ZS.setv_a, h49, h52, Int.toNat_natCast,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    split_ifs <;> simp_all
  have hZ1a : Z1.a = Z.a := by simp [hZ1, keyA, seqs, zsl]
  have hok1 : zok w keyA Z := by
    simp only [keyA, seqs, zok_seq, zok, zsl, ZS.setv_v, h49, h52, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Int.toNat_natCast, and_true, true_and]
    exact ⟨⟨by omega, hia', hia⟩, ⟨by omega, hib', hib⟩⟩
  have h57 : Z1.v 57 = Z.a aAS ia + Z.a aBSO ib := by rw [hZ1v]; simp
  have h28 : Z1.v 28 = Z.v 28 := by rw [hZ1v]; simp
  have hres := zsl_res 59 57 28 60 (by decide) (by decide) (by decide) (by decide) (by decide) Z1
    (by rw [h28]; exact hp)
  have hokr := zok_res (w := w) (by omega) 59 57 28 60 (by decide) (by decide) (by decide)
    (by decide) (by decide) Z1 (by rw [h57]; exact hs1) (by rw [h57]; exact hs2)
    (by rw [h28]; exact hp) (by rw [h28]; exact hp2)
  set Z2 := zsl (resHS 59 57 28 60) Z1 with hZ2
  refine ⟨⟨hok1, hokr, by simp [keyB, seqs, zok]⟩, ?_, ?_⟩
  · simp only [keyHS, zsl_seq]
    rw [← hZ1, ← hZ2, hres]
    simp only [keyB, seqs, zsl, ZS.setv_v, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hZ1v, hZ1v, hZ1v]; simp
  · simp only [keyHS, zsl_seq]
    rw [← hZ1, ← hZ2, hres]
    simp [keyB, seqs, zsl, hZ1a]

lemma preO_spec (Z : ZS) (SB RB t L : ℕ) (h33 : Z.v 33 = SB) (h34 : Z.v 34 = RB) (h46 : Z.v 46 = t)
    (hL : Z.v vL = L) (hLpos : 0 < L) (W1 : Win w (SB + t)) (W2 : Win w (RB + t % L))
    (ht : (t : ℤ) < 2 ^ (w - 1)) (hLw : (L : ℤ) < 2 ^ (w - 1)) :
    zok w preO Z ∧ (zsl preO Z).v 49 = Z.a aSIG (SB + t) ∧
      (zsl preO Z).v 51 = Z.a aRHO (RB + t % L) ∧ (zsl preO Z).a = Z.a := by
  have W1' := Win_lt W1
  have W2' := Win_lt W2
  have hm : ((t : ℤ) % (L : ℤ)) = ((t % L : ℕ) : ℤ) := by push_cast; rfl
  have e1 : ((SB : ℤ) + t).toNat = SB + t := by omega
  have e2 : ((RB : ℤ) + ((t % L : ℕ) : ℤ)).toNat = RB + t % L := by omega
  simp only [preO, vL] at hL ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [seqs, zok_seq, zok, zsl, ZS.setv_v, ZS.setv_a, h33, h34, h46, hL, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, and_true, true_and, hm]
    push_cast at W1' W2'
    refine ⟨⟨by omega, W1', by rw [e1]; exact W1⟩, ⟨by omega, ht, by omega, hLw⟩,
      ⟨by omega, by omega, by rw [e2]; exact W2⟩⟩
  · simp only [seqs, zsl, ZS.setv_v, ZS.setv_a, h33, h46, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      e1]
  · simp only [seqs, zsl, ZS.setv_v, ZS.setv_a, h34, h46, hL, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hm, e2]
  · simp [seqs, zsl]

lemma preI_spec (Z : ZS) (ι0 : ℤ) (n ib : ℕ) (h49 : Z.v 49 = ι0) (hN : Z.v vN = n)
    (h52 : Z.v 52 = ib) (h54 : Z.v 54 = 1) (h0 : 0 ≤ ι0) (W : Win w (ι0.toNat * n + ib)) :
    zok w preI Z ∧ (zsl preI Z).v 56 = Z.a aMK (ι0.toNat * n + ib) - 1 ∧ (zsl preI Z).a = Z.a := by
  have W' := Win_lt W
  have e : (ι0 * n + ib).toNat = ι0.toNat * n + ib := by
    have : ι0 = (ι0.toNat : ℤ) := by omega
    rw [this]; push_cast; simp only [Int.toNat_natCast]; norm_cast
  simp only [preI, vN] at hN ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [seqs, zok_seq, zok, zsl, ZS.setv_v, ZS.setv_a, h49, h52, hN, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, and_true, true_and, e]
    push_cast at W'
    refine ⟨by positivity, ?_, W⟩
    have : ((ι0.toNat * n + ib : ℕ) : ℤ) = ι0 * n + ib := by
      rw [← e]; exact Int.toNat_of_nonneg (by positivity)
    omega
  · simp only [seqs, zsl, ZS.setv_v, ZS.setv_a, h49, h52, hN, h54, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, e]
  · simp [seqs, zsl]

lemma Fr.out {s : HS} (hs : ∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → wvS s y = false)
    (ha : ∀ u, waS s u = false) {A A' : St w} (h : Fr s A A') :
    (∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → A'.v y = A.v y) ∧ (∀ u, A'.a u = A.a u) :=
  ⟨fun y hy => h.1 y (hs y hy), fun u => h.2.1 u (ha u)⟩

lemma preO_wv : ∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → wvS preO y = false := by decide
lemma preO_wv2 : ∀ y : Fin NV, y.val < 46 → y ≠ 45 → wvS preO y = false := by decide
lemma preO_wa : ∀ u, waS preO u = false := by decide
lemma preI_wv : ∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → wvS preI y = false := by decide
lemma preI_wv2 : ∀ y : Fin NV, y.val < 55 → y ≠ 45 → wvS preI y = false := by decide
lemma preI_wa : ∀ u, waS preI u = false := by decide
lemma preI_wv3 : ∀ y : Fin NV, y.val < 55 → wvS preI y = false := by decide
lemma keyHS_wv3 : ∀ y : Fin NV, y.val < 57 → wvS keyHS y = false := by decide
lemma keyHS_wv : ∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → wvS keyHS y = false := by decide
lemma keyHS_wv2 : ∀ y : Fin NV, y.val < 57 → y ≠ 45 → wvS keyHS y = false := by decide
lemma keyHS_wa : ∀ u, waS keyHS u = false := by decide

lemma zcost_preO : zcost preO ≤ 63 := by
  simp only [preO, seqs, zcost]; linarith [cA_le aSIG, cA_le aRHO]
lemma zcost_preI : zcost preI ≤ 33 := by
  simp only [preI, seqs, zcost]; linarith [cA_le aMK]
lemma zcost_keyHS : zcost keyHS ≤ 93 := by
  have := zcost_res 59 57 28 60
  simp only [keyHS, keyA, keyB, seqs, zcost]; linarith [cA_le aAS, cA_le aBSO]

lemma toInt_one_w (hw : 16 ≤ w) : (1 : BitVec w).toInt = 1 := by
  rw [← iv_one]
  exact toInt_iv_nat (by norm_num)
    (by have : (2:ℤ) ^ 1 ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith)

theorem passHS_runs (body : HS) (P : PD) (hP : P.Good w) (Inv : ℕ → St w → Prop) (costB : ℕ)
    (hfr : ∀ q (A A' : St w), Inv q A →
      (∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → A'.v y = A.v y) → (∀ u, A'.a u = A.a u) →
      Inv q A')
    (hskip : ∀ q < P.D.n * P.D.n, ¬ P.D.unm q → ∀ A, Inv q A → Inv (q + 1) A)
    (hbody : ∀ q < P.D.n * P.D.n, P.D.unm q → ∀ (A : St w) c, Inv q A → PassCtx P A →
       (A.v 61).toInt = P.D.keyQ q → A.v 54 = 1 →
       Runs E body A c costB (fun A' c' => c' = c ∧ Inv (q + 1) A' ∧ Agree 62 A A'))
    (A : St w) (c : ℕ) (hA : PassCtx P A) (h0 : Inv 0 A) :
    Runs E (passHS body) A c (P.D.n * (P.D.n * (costB + 140) + 90) + 12)
      (fun A' c' => c' = c ∧ Inv (P.D.n * P.D.n) A' ∧ Agree 46 A A') := by
  obtain ⟨hOk, hw, hK0, hSB, hRB, hnn, hLp, hM, hasb, hbsb⟩ := hP
  have hK0' := Win_lt hK0
  have hnw : (P.D.n : ℤ) < 2 ^ (w - 1) := by omega
  have hLpos := hOk.hL
  have hppos := hOk.hp
  have hLw : (P.D.L : ℤ) < 2 ^ (w - 1) := by omega
  have hpLe : P.D.p ≤ P.D.L * P.D.p := Nat.le_mul_of_pos_left _ hLpos
  have hnK : P.D.n * P.D.n ≤ P.K0 := by
    rcases Nat.eq_zero_or_pos (P.D.n * P.D.n) with h0 | h0
    · omega
    · have := Nat.le_mul_of_pos_right (P.D.n * P.D.n) h0; omega
  have Hout := forLoop_runs (E := E) 46 vN 47 48 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq preO (forLoop 52 vN 53 54 (innerHS body))) P.D.n
    (P.D.n * (costB + 140) + 83) hnw
    (fun t A' c' => c' = c ∧ Inv (t * P.D.n) A' ∧ Agree 46 A A') ?_ ?_ A c
    ⟨rfl, by simpa using h0, Agree.refl _ _⟩ hA.1
  · exact Hout.mono (le_of_eq (by ring)) (fun A' c' h => h.1)
  · rintro t A' c' x u hx ⟨h1, h2, h3⟩
    have hx46 : 46 ≤ x.val ∧ x.val < 62 := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨h1, hfr _ _ _ h2 (fun y hy => ?_) (fun u => rfl), fun y hy hy' => ?_, h3.2⟩
    · rw [St.setv_v, if_neg (by rintro rfl; exact hy hx46)]
    · rw [St.setv_v, if_neg (by rintro rfl; omega)]; exact h3.1 y hy hy'
  · intro t ht A1 c1 ⟨rfl, hI1, hAg1⟩ hi hone hN1
    have hC1 : PassCtx P A1 := hA.congr hAg1
    have hC1' := hC1
    obtain ⟨c1N, c1L, c1p, c1SB, c1RB, c1AS, c1BSO, c1MK, c1SIG, c1RHO⟩ := hC1'
    have htw : (t : ℤ) < 2 ^ (w - 1) := by omega
    have hO := preO_spec (w := w) (toZ A1) P.SB P.RB t P.D.L (by simpa using c1SB)
      (by simpa using c1RB) (by simpa using hi) (by simpa using c1L) hLpos (hK0.mono (by omega))
      (hK0.mono (by have := Nat.mod_lt t hLpos; omega)) htw hLw
    refine Runs.seq' ((Runs.frame (zrun preO A1 hO.1 c1)).mono zcost_preO (fun A' c' h => h))
      (fun A2 c2 h2 => ?_) (k2 := P.D.n * (costB + 133 + 7) + 12)
      (by rw [show costB + 133 + 7 = costB + 140 by ring]; omega)
    obtain ⟨⟨hA2, rfl⟩, hfr2⟩ := h2
    have hag12 : Agree 46 A1 A2 := Fr.agree preO_wv2 (fun u _ => preO_wa u) hfr2
    have hout2 := Fr.out preO_wv preO_wa hfr2
    have hC2 : PassCtx P A2 := hC1.congr hag12
    have h49 : A2.v 49 = A1.a aSIG (P.SB + t) := by rw [hA2, emb_v, hO.2.1, toZ_a, iv_toInt]
    have h51 : A2.v 51 = A1.a aRHO (P.RB + t % P.D.L) := by
      rw [hA2, emb_v, hO.2.2.1, toZ_a, iv_toInt]
    have h46 : A2.v 46 = A1.v 46 := hfr2.1 46 (by decide)
    have h48 : A2.v 48 = A1.v 48 := hfr2.1 48 (by decide)
    have hN2 : A2.v vN = A1.v vN := hout2.1 vN (by decide)
    have hι := hOk.ιmem ht
    have Hin := forLoop_runs (E := E) 52 vN 53 54 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (innerHS body) P.D.n (costB + 133) hnw
      (fun ib A' c' => c' = c2 ∧ Inv (t * P.D.n + ib) A' ∧ Agree 52 A2 A') ?_ ?_ A2 c2
      ⟨rfl, hfr _ _ _ hI1 hout2.1 hout2.2, Agree.refl _ _⟩ (by rw [hN2]; exact hN1)
    · refine Hin.mono le_rfl ?_
      rintro A7 c7 ⟨⟨rfl, hI7, hAg7⟩, -⟩
      have h7 : ∀ y : Fin NV, y.val < 52 → y ≠ 45 → A7.v y = A2.v y := hAg7.1
      refine ⟨⟨rfl, by rw [Nat.succ_mul]; exact hI7, hAg1.trans (hag12.trans (hAg7.mono (by omega)))⟩,
        ?_, ?_, ?_⟩
      · rw [h7 46 (by decide) (by decide), h46]
      · rw [h7 vN (by decide) (by decide), hN2]
      · rw [h7 48 (by decide) (by decide), h48]
    · rintro ib A' c' x u hx ⟨h1, h2, h3⟩
      have hx46 : 52 ≤ x.val ∧ x.val < 62 := by rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨h1, hfr _ _ _ h2 (fun y hy => ?_) (fun u => rfl), fun y hy hy' => ?_, h3.2⟩
      · rw [St.setv_v, if_neg (by rintro rfl; omega)]
      · rw [St.setv_v, if_neg (by rintro rfl; omega)]; exact h3.1 y hy hy'
    · intro ib hib A3 c3 ⟨rfl, hI3, hAg3⟩ hi3 hone3 hn3
      have h3 : ∀ y : Fin NV, y.val < 52 → y ≠ 45 → A3.v y = A2.v y := hAg3.1
      have hC3 : PassCtx P A3 := hC2.congr (hAg3.mono (by omega))
      have hq : t * P.D.n + ib < P.D.n * P.D.n := by
        calc t * P.D.n + ib < t * P.D.n + P.D.n := by omega
          _ = (t + 1) * P.D.n := by ring
          _ ≤ P.D.n * P.D.n := Nat.mul_le_mul_right _ ht
      have hqd : (t * P.D.n + ib) / P.D.n = t := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hib]; simp
      have hqm : (t * P.D.n + ib) % P.D.n = ib := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hib]
      set ι0 := P.D.ι.getD t 0 with hι0
      have h49' : (A3.v 49).toInt = ι0 := by
        rw [h3 49 (by decide) (by decide), h49]; exact c1SIG t ht
      have h51' : (A3.v 51).toInt = P.D.ρ.getD (t % P.D.L) 0 := by
        rw [h3 51 (by decide) (by decide), h51]; exact c1RHO _ (Nat.mod_lt t hLpos)
      have h54 : (A3.v 54).toInt = 1 := by rw [hone3]; exact toInt_one_w hw
      have hιn : ι0.toNat < P.D.n := by omega
      have hmk : ι0.toNat * P.D.n + ib < P.D.n * P.D.n := by
        calc ι0.toNat * P.D.n + ib < ι0.toNat * P.D.n + P.D.n := by omega
          _ = (ι0.toNat + 1) * P.D.n := by ring
          _ ≤ P.D.n * P.D.n := Nat.mul_le_mul_right _ hιn
      have hWmk : Win w (ι0.toNat * P.D.n + ib) := hK0.mono (by omega)
      have hI := preI_spec (w := w) (toZ A3) ι0 P.D.n ib (by simpa using h49')
        (by simpa using hC3.1) (by simpa using hi3) (by simpa using h54) hι.1 hWmk
      have hMK := hC3.2.2.2.2.2.2.2.1 ι0.toNat ib hιn hib
      have haQ : P.D.aQ (t * P.D.n + ib) = P.D.as.getD ι0.toNat 0 := by unfold LD.aQ; rw [hqd]
      have hbQ : P.D.bQ (t * P.D.n + ib) = P.D.bso.getD ib 0 := by unfold LD.bQ; rw [hqm]
      refine Runs.seq' ((Runs.frame (zrun preI A3 hI.1 c3)).mono zcost_preI (fun A' c' h => h))
        (fun A4 c4 h4 => ?_) (k2 := (93 + costB) + 5) (by omega)
      obtain ⟨⟨hA4, rfl⟩, hfr4⟩ := h4
      have hout4 := Fr.out preI_wv preI_wa hfr4
      have hag34 : Agree 52 A3 A4 := Fr.agree (fun y a b => preI_wv2 y (by omega) b)
        (fun u _ => preI_wa u) hfr4
      have h56 : (A4.v 56).toInt =
          (if P.D.as.getD ι0.toNat 0 + P.D.bso.getD ib 0 ∈ markedSet P.D.R P.D.B then 1 else 0) - 1 := by
        rw [hA4, emb_v, hI.2.1, toZ_a, hMK]
        have hp2 : (0:ℤ) < 2 ^ (w - 1) := by positivity
        split_ifs
        · norm_num
        · exact toInt_iv' (by omega) (by linarith) (by linarith)
      have e1 : ∀ y : Fin NV, y.val < 55 → A4.v y = A3.v y := fun y hy =>
        hfr4.1 y (preI_wv3 y hy)
      refine (Runs.ite (x := 56) (ka := 93 + costB) (kb := 0) (fun hneg => ?_) (fun hnn => ?_)).mono (by simp) (fun A' c' h => h)
      · -- unmarked: compute the key, run the body
        have hunm : P.D.unm (t * P.D.n + ib) := by
          unfold LD.unm; rw [haQ, hbQ]
          intro hm; rw [h56, if_pos hm] at hneg; omega
        have hasI := hasb ι0.toNat hιn
        have hbsI := hbsb ib hib
        have hpw : (P.D.p : ℤ) < 2 ^ (w - 1) := by omega
        have hw2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hK := keyHS_spec (w := w) (toZ A4) hw ι0.toNat ib
          (by simp only [toZ_v]; rw [e1 49 (by decide), h49']; omega)
          (by simp only [toZ_v]; rw [e1 52 (by decide)]; exact hi3)
          (hK0.mono (by omega)) (hK0.mono (by omega))
          (by simp only [toZ_a]; rw [hout4.2, hout4.2, hC3.2.2.2.2.2.1 _ hιn, hC3.2.2.2.2.2.2.1 _ hib]
              linarith [le_abs_self (P.D.as.getD ι0.toNat 0), neg_abs_le (P.D.as.getD ι0.toNat 0),
                le_abs_self (P.D.bso.getD ib 0), neg_abs_le (P.D.bso.getD ib 0)])
          (by simp only [toZ_a]; rw [hout4.2, hout4.2, hC3.2.2.2.2.2.1 _ hιn, hC3.2.2.2.2.2.2.1 _ hib]
              linarith [le_abs_self (P.D.as.getD ι0.toNat 0), neg_abs_le (P.D.as.getD ι0.toNat 0),
                le_abs_self (P.D.bso.getD ib 0), neg_abs_le (P.D.bso.getD ib 0)])
          (by simp only [toZ_v]; rw [e1 28 (by decide), hC3.2.2.1]; omega)
          (by simp only [toZ_v]; rw [e1 28 (by decide), hC3.2.2.1]; omega)
        refine Runs.seq' ((Runs.frame (zrun keyHS A4 hK.1 c4)).mono zcost_keyHS (fun A' c' h => h))
          (fun A5 c5 h5 => ?_) le_rfl
        obtain ⟨⟨hA5, rfl⟩, hfr5⟩ := h5
        have hout5 := Fr.out keyHS_wv keyHS_wa hfr5
        have hag45 : Agree 52 A4 A5 := Fr.agree (fun y a b => keyHS_wv2 y (by omega) b)
          (fun u _ => keyHS_wa u) hfr5
        have e2 : ∀ y : Fin NV, y.val < 57 → A5.v y = A4.v y := fun y hy =>
          hfr5.1 y (keyHS_wv3 y hy)
        have hkeyv : (A5.v 61).toInt = P.D.keyQ (t * P.D.n + ib) := by
          rw [hA5, emb_v, hK.2.1]
          simp only [toZ_v, toZ_a]
          rw [e1 51 (by decide), h51', e1 28 (by decide), hC3.2.2.1, hout4.2, hout4.2,
            hC3.2.2.2.2.2.1 _ hιn, hC3.2.2.2.2.2.2.1 _ hib]
          have hρ0 : 0 ≤ P.D.ρ.getD (t % P.D.L) 0 := by
            have := hOk.labQ_lt (t * P.D.n + ib)
            have hk : t % P.D.L < P.D.ρ.length := by
              rw [hOk.ρp.length_eq, idxL_length]; exact Nat.mod_lt _ hLpos
            have hm : P.D.ρ.getD (t % P.D.L) 0 ∈ P.D.ρ := by
              rw [List.getD_eq_getElem P.D.ρ 0 hk]; exact List.getElem_mem _
            exact ((mem_idxL _ _).mp (hOk.ρp.subset hm)).1
          have hkq : ((P.D.keyQ (t * P.D.n + ib) : ℕ) : ℤ) =
              P.D.ρ.getD (t % P.D.L) 0 * P.D.p +
                (P.D.as.getD ι0.toNat 0 + P.D.bso.getD ib 0) % P.D.p := by
            unfold LD.keyQ LD.labQ residue
            rw [hqd, haQ, hbQ]
            have := Int.emod_nonneg (P.D.as.getD ι0.toNat 0 + P.D.bso.getD ib 0)
              (show (P.D.p : ℤ) ≠ 0 by omega)
            push_cast
            rw [Int.toNat_of_nonneg hρ0, Int.toNat_of_nonneg this]
          rw [← hkq]
          have := hOk.keyQ_lt (t * P.D.n + ib)
          exact toInt_iv_nat (by positivity) (by omega)
        have hC5 : PassCtx P A5 := hC3.congr ((hag34.trans hag45).mono (by omega))
        have hI5 : Inv (t * P.D.n + ib) A5 := by
          refine hfr _ _ _ (hfr _ _ _ hI3 hout4.1 hout4.2) hout5.1 hout5.2
        have h54' : A5.v 54 = 1 := by rw [e2 54 (by decide), e1 54 (by decide), hone3]
        refine (hbody _ hq hunm A5 c5 hI5 hC5 hkeyv h54').mono le_rfl ?_
        rintro A6 c6 ⟨rfl, hI6, hAg6⟩
        have h6 : ∀ y : Fin NV, y.val < 62 → y ≠ 45 → A6.v y = A5.v y := hAg6.1
        refine ⟨⟨rfl, hI6, hAg3.trans (hag34.trans (hag45.trans (hAg6.mono (by omega))))⟩, ?_, ?_, ?_⟩
        · rw [h6 52 (by decide) (by decide), e2 52 (by decide), e1 52 (by decide)]
        · rw [h6 vN (by decide) (by decide), e2 vN (by decide), e1 vN (by decide)]
        · rw [h6 54 (by decide) (by decide), e2 54 (by decide), e1 54 (by decide)]
      · -- marked: skip
        have hm : ¬ P.D.unm (t * P.D.n + ib) := by
          unfold LD.unm; rw [haQ, hbQ]
          intro hm; apply hnn; rw [h56, if_neg hm]; omega
        refine Runs.done ⟨⟨rfl, hskip _ hq hm _ (hfr _ _ _ hI3 hout4.1 hout4.2),
          hAg3.trans hag34⟩, ?_, ?_, ?_⟩
        · rw [e1 52 (by decide)]
        · rw [e1 vN (by decide)]
        · rw [e1 54 (by decide)]

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (labelOf)

variable {w : ℕ} {E : Env}

attribute [local simp] iv_toInt

def body1 : HS := seqs [.aget 62 aCNT 61, .add 45 45 62, .add 45 45 62, .add 45 45 54,
  .add 62 62 54, .aset aCNT 61 62]
def body2 : HS := seqs [.setc 62 0, .aset aCNT 61 62]

lemma body1_wv : ∀ y : Fin NV, y.val < 62 → y ≠ 45 → wvS body1 y = false := by decide
lemma body1_wa : ∀ u : Fin NA, u ≠ aCNT → waS body1 u = false := by decide
lemma body2_wv : ∀ y : Fin NV, y.val < 62 → y ≠ 45 → wvS body2 y = false := by decide
lemma body2_wa : ∀ u : Fin NA, u ≠ aCNT → waS body2 u = false := by decide
lemma body2_wv45 : wvS body2 45 = false := by decide

lemma zcost_body1 : zcost body1 ≤ 64 := by
  simp only [body1, seqs, zcost]; linarith [cA_le aCNT]
lemma zcost_body2 : zcost body2 ≤ 32 := by
  simp only [body2, seqs, zcost, cC_0]; linarith [cA_le aCNT]

/-- Pass-1 invariant: `CNT` holds the counts, `sl` the sum of squares. -/
def Inv1 (P : PD) (q : ℕ) (A : St w) : Prop :=
  (∀ x < P.M, (A.a aCNT x).toInt = P.D.cnt q x) ∧
    (A.v 45).toInt = ∑ x ∈ Finset.range P.M, P.D.cnt q x ^ 2

def Inv2 (P : PD) (S0 : ℤ) (q : ℕ) (A : St w) : Prop :=
  (∀ x < P.M, (A.a aCNT x).toInt =
      if 0 < P.D.cnt q x then (0 : ℤ) else (P.D.cnt (P.D.n * P.D.n) x : ℤ)) ∧
    (A.v 45).toInt = S0

theorem body1_runs (P : PD) (hP : P.Good w) (q : ℕ) (hq : q < P.D.n * P.D.n) (hu : P.D.unm q)
    (A : St w) (c : ℕ) (hI : Inv1 P q A) (hk : (A.v 61).toInt = P.D.keyQ q) (h54 : A.v 54 = 1) :
    Runs E body1 A c 64 (fun A' c' => c' = c ∧ Inv1 P (q + 1) A' ∧ Agree 62 A A') := by
  obtain ⟨hOk, hw, hK0, hSB, hRB, hnn, hLp, hM, -, -⟩ := hP
  have hK0' := Win_lt hK0
  have hkM : P.D.keyQ q < P.M := (hOk.keyQ_lt q).trans_le hLp
  have h54' : (A.v 54).toInt = 1 := by rw [h54]; exact toInt_one_w hw
  set k := P.D.keyQ q with hkdef
  have hz : zok w body1 (toZ A) := by
    simp only [body1, seqs, zok_seq, zok, zsl, ZS.setv_v, ZS.setv_a, toZ_v, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, and_true, true_and, hk, Int.toNat_natCast]
    exact ⟨⟨by omega, by omega, hK0.mono (by omega)⟩, ⟨by omega, by omega, hK0.mono (by omega)⟩⟩
  refine ((Runs.frame (zrun body1 A hz c)).mono zcost_body1 (fun A' c' h => h)).mono le_rfl ?_
  rintro A' c' ⟨⟨rfl, rfl⟩, hfr⟩
  have hck := hI.1 k hkM
  have hcs := LD.cnt_succ (D := P.D) q
  have hcle := P.D.cnt_le q k
  have hsq := P.D.cnt_sq_le (q + 1) P.M
  have hqq : (q + 1) * (q + 1) ≤ P.D.n * P.D.n * (P.D.n * P.D.n) := Nat.mul_le_mul hq hq
  have hnK : P.D.n * P.D.n < P.K0 := by
    rcases Nat.eq_zero_or_pos (P.D.n * P.D.n) with h0 | h0
    · omega
    · have := Nat.le_mul_of_pos_right (P.D.n * P.D.n) h0; omega
  have hsK : ∑ x ∈ Finset.range P.M, P.D.cnt (q + 1) x ^ 2 < P.K0 := by omega
  have hsK' : ((∑ x ∈ Finset.range P.M, P.D.cnt (q + 1) x ^ 2 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((∑ x ∈ Finset.range P.M, P.D.cnt (q + 1) x ^ 2 : ℕ) : ℤ) < P.K0 := by exact_mod_cast hsK
    linarith
  have hcK : ((P.D.cnt q k + 1 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : P.D.cnt q k + 1 < P.K0 := by omega
    have : ((P.D.cnt q k + 1 : ℕ) : ℤ) < P.K0 := by exact_mod_cast this
    linarith
  refine ⟨rfl, ⟨fun x hx => ?_, ?_⟩, Fr.agree body1_wv body1_wa hfr⟩
  · simp only [body1, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_a, toZ_v, toZ_a, emb_a,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, true_and, hk, Int.toNat_natCast, h54']
    rw [hcs x]
    by_cases hxk : x = k
    · have hh : P.D.unm q ∧ P.D.keyQ q = x := ⟨hu, hkdef.symm.trans hxk.symm⟩
      rw [if_pos hxk, if_pos hh, hxk, hck]
      have := toInt_iv_nat (w := w) (x := ((P.D.cnt q k + 1 : ℕ) : ℤ)) (by positivity) hcK
      push_cast at this ⊢; exact this
    · rw [if_neg hxk, if_neg (show ¬ (P.D.unm q ∧ P.D.keyQ q = x) from fun h => hxk (h.2.symm.trans hkdef.symm)), iv_toInt, hI.1 x hx]; simp
  · simp only [body1, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_v, toZ_v, toZ_a, emb_v,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, hk, Int.toNat_natCast, h54']
    rw [hck, hI.2]
    have hb : ∀ x, P.D.cnt (q + 1) x = P.D.cnt q x + if x = k then 1 else 0 := by
      intro x; rw [hcs x]; congr 1
      by_cases hxk : x = k
      · rw [if_pos hxk, if_pos ⟨hu, hkdef.symm.trans hxk.symm⟩]
      · rw [if_neg hxk, if_neg (show ¬ (P.D.unm q ∧ P.D.keyQ q = x) from
          fun h => hxk (h.2.symm.trans hkdef.symm))]
    have hsum : ∑ x ∈ Finset.range P.M, P.D.cnt (q + 1) x ^ 2 =
        ∑ x ∈ Finset.range P.M, P.D.cnt q x ^ 2 + (2 * P.D.cnt q k + 1) := by
      simp only [hb]; exact LD.sum_sq_bump _ _ k (Finset.mem_range.mpr hkM)
    rw [hsum]
    have : ((∑ x ∈ Finset.range P.M, P.D.cnt q x ^ 2 : ℕ) : ℤ) + P.D.cnt q k + P.D.cnt q k + 1 =
        ((∑ x ∈ Finset.range P.M, P.D.cnt q x ^ 2 + (2 * P.D.cnt q k + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]
    rw [← hsum]
    exact toInt_iv_nat (by positivity) hsK'

theorem body2_runs (P : PD) (hP : P.Good w) (S0 : ℤ) (q : ℕ) (hq : q < P.D.n * P.D.n)
    (hu : P.D.unm q) (A : St w) (c : ℕ) (hI : Inv2 P S0 q A) (hk : (A.v 61).toInt = P.D.keyQ q) :
    Runs E body2 A c 32 (fun A' c' => c' = c ∧ Inv2 P S0 (q + 1) A' ∧ Agree 62 A A') := by
  obtain ⟨hOk, hw, hK0, hSB, hRB, hnn, hLp, hM, -, -⟩ := hP
  have hK0' := Win_lt hK0
  have hkM : P.D.keyQ q < P.M := (hOk.keyQ_lt q).trans_le hLp
  set k := P.D.keyQ q with hkdef
  have hz : zok w body2 (toZ A) := by
    simp only [body2, seqs, zok_seq, zok, zsl, ZS.setv_v, ZS.setv_a, toZ_v, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, and_true, true_and, hk, Int.toNat_natCast]
    exact ⟨by omega, by omega, hK0.mono (by omega)⟩
  refine ((Runs.frame (zrun body2 A hz c)).mono zcost_body2 (fun A' c' h => h)).mono le_rfl ?_
  rintro A' c' ⟨⟨rfl, rfl⟩, hfr⟩
  have hcs := LD.cnt_succ (D := P.D) q
  refine ⟨rfl, ⟨fun x hx => ?_, ?_⟩, Fr.agree body2_wv body2_wa hfr⟩
  · simp only [body2, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_a, toZ_v, toZ_a, emb_a,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, true_and, hk, Int.toNat_natCast]
    rw [hcs x]
    by_cases hxk : x = k
    · have hh : P.D.unm q ∧ P.D.keyQ q = x := ⟨hu, hkdef.symm.trans hxk.symm⟩
      rw [if_pos hxk, if_pos hh, if_pos (by omega)]; simp
    · rw [if_neg hxk, if_neg (show ¬ (P.D.unm q ∧ P.D.keyQ q = x) from fun h => hxk (h.2.symm.trans hkdef.symm)), Nat.add_zero, iv_toInt, hI.1 x hx]
  · rw [hfr.1 45 body2_wv45]; exact hI.2

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (labelOf)

variable {w : ℕ} {E : Env}

attribute [local simp] iv_toInt

def slotHS : HS := seqs [.mul 33 21 vK, .add 33 33 30, .mul 34 33 vL, .mul 33 33 vN]
def tailHS : HS := .seq (.sub 35 vTH 45) (.ite 35 (.setc 29 0) .skip)
def chkHS : HS :=
  .seq slotHS (.seq (.setc 45 0) (.seq (passHS body1) (.seq (passHS body2) tailHS)))

lemma slotHS_spec (Z : ZS) (j k K n L : ℕ) (h21 : Z.v 21 = j) (h30 : Z.v 30 = k) (hK : Z.v vK = K)
    (hN : Z.v vN = n) (hL : Z.v vL = L) :
    zok w slotHS Z ∧ (zsl slotHS Z).v 33 = ((j * K + k) * n : ℕ) ∧
      (zsl slotHS Z).v 34 = ((j * K + k) * L : ℕ) ∧ (zsl slotHS Z).a = Z.a := by
  simp only [vK, vN, vL] at hK hN hL
  refine ⟨by simp [slotHS, seqs, zok, zsl], ?_, ?_, by simp [slotHS, seqs, zsl]⟩
  · simp only [slotHS, seqs, zsl, ZS.setv_v, Fin.isValue, Fin.reduceEq, ↓reduceIte, h21, h30, hK,
      hN, vK, vN, vL]
    push_cast; ring
  · simp only [slotHS, seqs, zsl, ZS.setv_v, Fin.isValue, Fin.reduceEq, ↓reduceIte, h21, h30, hK,
      hL, vK, vN, vL]
    push_cast; ring

lemma slotHS_wv : ∀ y : Fin NV, y ≠ 33 → y ≠ 34 → wvS slotHS y = false := by decide
lemma slotHS_wa : ∀ u, waS slotHS u = false := by decide

lemma chk_cost (n : ℕ) : 4 + (2 + ((n * (n * (64 + 140) + 90) + 12) +
    ((n * (n * (32 + 140) + 90) + 12) + 8))) ≤ 400 * (n + 1) ^ 2 := by nlinarith

theorem chkHS_runs (P : PD) (hP : P.Good w) (θ j k K : ℕ) (okv : ℤ) (A : St w) (c : ℕ)
    (hSB : P.SB = (j * K + k) * P.D.n) (hRB : P.RB = (j * K + k) * P.D.L)
    (h21 : (A.v 21).toInt = j) (h30 : (A.v 30).toInt = k) (hK : (A.v vK).toInt = K)
    (hN : (A.v vN).toInt = P.D.n) (hL : (A.v vL).toInt = P.D.L) (h28 : (A.v 28).toInt = P.D.p)
    (hAS : ∀ i < P.D.n, (A.a aAS i).toInt = P.D.as.getD i 0)
    (hBSO : ∀ i < P.D.n, (A.a aBSO i).toInt = P.D.bso.getD i 0)
    (hMK : ∀ ia ib, ia < P.D.n → ib < P.D.n → (A.a aMK (ia * P.D.n + ib)).toInt =
      if P.D.as.getD ia 0 + P.D.bso.getD ib 0 ∈ markedSet P.D.R P.D.B then 1 else 0)
    (hSIG : ∀ t < P.D.n, (A.a aSIG (P.SB + t)).toInt = P.D.ι.getD t 0)
    (hRHO : ∀ t < P.D.L, (A.a aRHO (P.RB + t)).toInt = P.D.ρ.getD t 0)
    (hTH : (A.v vTH).toInt = θ) (hθ : θ ≤ P.K0)
    (hCNT : ∀ x < P.M, (A.a aCNT x).toInt = 0) (h29 : (A.v 29).toInt = okv) :
    Runs E chkHS A c (400 * (P.D.n + 1) ^ 2) (fun A' c' => c' = c ∧
      (∀ x < P.M, (A'.a aCNT x).toInt = 0) ∧
      (A'.v 29).toInt = (if squaredLoad P.D.B P.D.R P.D.p
        (fun a : P.D.as.toFinset => labelOf P.D.L hP.1.hL P.D.σ P.D.ρ a.1) ≤ θ then okv else 0) ∧
      (∀ y : Fin NV, y.val < 33 → y ≠ 29 → A'.v y = A.v y) ∧
      (∀ u : Fin NA, u ≠ aCNT → A'.a u = A.a u)) := by
  have hP' := hP
  obtain ⟨hOk, hw, hK0, hSBK, hRBK, hnn, hLp, hM, -, -⟩ := hP'
  have hK0' := Win_lt hK0
  have hs := slotHS_spec (w := w) (toZ A) j k K P.D.n P.D.L (by simpa using h21) (by simpa using h30)
    (by simpa using hK) (by simpa using hN) (by simpa using hL)
  refine Runs.seq' (Runs.frame (zrun slotHS A hs.1 c)) (fun A1 c1 h1 => ?_) (k1 := 4)
    (k2 := 2 + ((P.D.n * (P.D.n * (64 + 140) + 90) + 12) +
      ((P.D.n * (P.D.n * (32 + 140) + 90) + 12) + 8))) (chk_cost P.D.n)
  obtain ⟨⟨hA1, rfl⟩, hfr1⟩ := h1
  have e1 : ∀ y : Fin NV, y ≠ 33 → y ≠ 34 → A1.v y = A.v y := fun y a b => hfr1.1 y (slotHS_wv y a b)
  have e1a : ∀ u, A1.a u = A.a u := fun u => hfr1.2.1 u (slotHS_wa u)
  have h33 : (A1.v 33).toInt = P.SB := by
    rw [hA1, emb_v, hs.2.1, hSB]; exact toInt_iv_nat (by positivity) (by rw [← hSB]; push_cast; omega)
  have h34 : (A1.v 34).toInt = P.RB := by
    rw [hA1, emb_v, hs.2.2.1, hRB]; exact toInt_iv_nat (by positivity) (by rw [← hRB]; push_cast; omega)
  set A2 := A1.setv 45 (BitVec.ofInt w 0) with hA2
  have e2 : ∀ y : Fin NV, y ≠ 45 → A2.v y = A1.v y := fun y hy => by simp [hA2, hy]
  have hC2 : PassCtx P A2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e2 vN (by decide), e1 vN (by decide) (by decide)]; exact hN
    · rw [e2 vL (by decide), e1 vL (by decide) (by decide)]; exact hL
    · rw [e2 28 (by decide), e1 28 (by decide) (by decide)]; exact h28
    · rw [e2 33 (by decide)]; exact h33
    · rw [e2 34 (by decide)]; exact h34
    · intro i hi; simp only [hA2, St.setv_a]; rw [e1a]; exact hAS i hi
    · intro i hi; simp only [hA2, St.setv_a]; rw [e1a]; exact hBSO i hi
    · intro ia ib a b; simp only [hA2, St.setv_a]; rw [e1a]; exact hMK ia ib a b
    · intro t ht; simp only [hA2, St.setv_a]; rw [e1a]; exact hSIG t ht
    · intro t ht; simp only [hA2, St.setv_a]; rw [e1a]; exact hRHO t ht
  have hI0 : Inv1 P 0 A2 := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [hA2, St.setv_a]; rw [e1a, hCNT x hx, LD.cnt_zero]; rfl
    · simp [hA2, LD.cnt_zero]
  refine Runs.step' (HExec.setc 45 0 A1 c1) ?_ (k2 := (P.D.n * (P.D.n * (64 + 140) + 90) + 12) +
      ((P.D.n * (P.D.n * (32 + 140) + 90) + 12) + 8)) (by rw [cC_0])
  have hfrI1 : ∀ q (A A' : St w), Inv1 P q A →
      (∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → A'.v y = A.v y) → (∀ u, A'.a u = A.a u) →
      Inv1 P q A' := by
    intro q A A' hI hv ha
    exact ⟨fun x hx => by rw [ha]; exact hI.1 x hx, by rw [hv 45 (by decide)]; exact hI.2⟩
  have hskip1 : ∀ q < P.D.n * P.D.n, ¬ P.D.unm q → ∀ A : St w, Inv1 P q A → Inv1 P (q + 1) A := by
    intro q _ hu A hI
    have hc : ∀ x, P.D.cnt (q + 1) x = P.D.cnt q x := fun x => by
      rw [LD.cnt_succ, if_neg (fun h => hu h.1)]; rfl
    exact ⟨fun x hx => by rw [hc]; exact hI.1 x hx, by simp only [hc]; exact hI.2⟩
  have H1 := passHS_runs (E := E) body1 P hP (Inv1 P) 64 hfrI1 hskip1
    (fun q hq hu A c hI _ hk h54 => body1_runs P hP q hq hu A c hI hk h54) A2 c1 hC2 hI0
  refine Runs.seq' H1 (fun A3 c3 h3 => ?_) le_rfl
  obtain ⟨rfl, hI3, hag3⟩ := h3
  set S0 : ℤ := ((∑ x ∈ Finset.range P.M, P.D.cnt (P.D.n * P.D.n) x ^ 2 : ℕ) : ℤ) with hS0
  have hC3 : PassCtx P A3 := hC2.congr hag3
  have hJ0 : Inv2 P S0 0 A3 := by
    refine ⟨fun x hx => ?_, hI3.2⟩
    rw [hI3.1 x hx, LD.cnt_zero, if_neg (lt_irrefl 0)]
  have hfrI2 : ∀ q (A A' : St w), Inv2 P S0 q A →
      (∀ y : Fin NV, ¬ (46 ≤ y.val ∧ y.val < 62) → A'.v y = A.v y) → (∀ u, A'.a u = A.a u) →
      Inv2 P S0 q A' := by
    intro q A A' hI hv ha
    exact ⟨fun x hx => by rw [ha]; exact hI.1 x hx, by rw [hv 45 (by decide)]; exact hI.2⟩
  have hskip2 : ∀ q < P.D.n * P.D.n, ¬ P.D.unm q → ∀ A : St w, Inv2 P S0 q A → Inv2 P S0 (q + 1) A := by
    intro q _ hu A hI
    have hc : ∀ x, P.D.cnt (q + 1) x = P.D.cnt q x := fun x => by
      rw [LD.cnt_succ, if_neg (fun h => hu h.1)]; rfl
    exact ⟨fun x hx => by rw [hc]; exact hI.1 x hx, hI.2⟩
  have H2 := passHS_runs (E := E) body2 P hP (Inv2 P S0) 32 hfrI2 hskip2
    (fun q hq hu A c hI _ hk _ => body2_runs P hP S0 q hq hu A c hI hk) A3 c3 hC3 hJ0
  refine Runs.seq' H2 (fun A4 c4 h4 => ?_) le_rfl
  obtain ⟨rfl, hI4, hag4⟩ := h4
  -- tail
  have hag24 := hag3.trans hag4
  have hS0eq : S0 = (squaredLoad P.D.B P.D.R P.D.p
      (fun a : P.D.as.toFinset => labelOf P.D.L hP.1.hL P.D.σ P.D.ρ a.1) : ℕ) := by
    rw [hS0, hOk.load_eq hLp]
  have hS0le : ∑ x ∈ Finset.range P.M, P.D.cnt (P.D.n * P.D.n) x ^ 2 < P.K0 := by
    have := P.D.cnt_sq_le (P.D.n * P.D.n) P.M; omega
  have hS0w : S0 < 2 ^ (w - 1) := by
    have : S0 < P.K0 := by rw [hS0]; exact_mod_cast hS0le
    linarith
  have hS00 : 0 ≤ S0 := by positivity
  have hTH4 : A4.v vTH = iv w θ := by
    rw [hag24.1 vTH (by decide) (by decide), e2 vTH (by decide), e1 vTH (by decide) (by decide),
      ← iv_toInt (A.v vTH), hTH]
  have h45 : A4.v 45 = iv w S0 := by rw [← iv_toInt (A4.v 45), hI4.2]
  have hθw : (θ : ℤ) < 2 ^ (w - 1) := by omega
  set A5 := A4.setv 35 (A4.v vTH - A4.v 45) with hA5
  have h35 : (A5.v 35).toInt = θ - S0 := by
    simp only [hA5, St.setv_v, if_true]
    rw [hTH4, h45, ← iv_sub]
    exact toInt_iv' (by omega) (by linarith) (by linarith)
  have hfin : ∀ A6 : St w, (A6.v 29).toInt = (if (θ : ℤ) - S0 < 0 then 0 else okv) →
      (∀ y : Fin NV, y ≠ 29 → A6.v y = A5.v y) → A6.a = A5.a →
      (∀ x < P.M, (A6.a aCNT x).toInt = 0) ∧
      (A6.v 29).toInt = (if squaredLoad P.D.B P.D.R P.D.p
        (fun a : P.D.as.toFinset => labelOf P.D.L hP.1.hL P.D.σ P.D.ρ a.1) ≤ θ then okv else 0) ∧
      (∀ y : Fin NV, y.val < 33 → y ≠ 29 → A6.v y = A.v y) ∧
      (∀ u : Fin NA, u ≠ aCNT → A6.a u = A.a u) := by
    intro A6 h29' hv6 ha6
    refine ⟨fun x hx => ?_, ?_, fun y hy hy' => ?_, fun u hu => ?_⟩
    · rw [ha6, hA5, St.setv_a, hI4.1 x hx]
      split_ifs with h
      · rfl
      · simp at h; simp [h]
    · rw [h29', hS0eq]
      by_cases hle : squaredLoad P.D.B P.D.R P.D.p
          (fun a : P.D.as.toFinset => labelOf P.D.L hP.1.hL P.D.σ P.D.ρ a.1) ≤ θ
      · rw [if_pos hle, if_neg (by push_cast; omega)]
      · rw [if_neg hle, if_pos (by push_cast; omega)]
    · rw [hv6 y hy', hA5, St.setv_v, if_neg (by rintro rfl; exact absurd hy (by decide)),
        hag24.1 y (by omega) (by rintro rfl; exact absurd hy (by decide)), e2 y
        (by rintro rfl; exact absurd hy (by decide)),
        e1 y (by rintro rfl; exact absurd hy (by decide)) (by rintro rfl; exact absurd hy (by decide))]
    · rw [ha6, hA5, St.setv_a, hag24.2 u hu]; simp only [hA2, St.setv_a]; rw [e1a]
  refine Runs.step' (HExec.sub 35 vTH 45 A4 c4) ?_ (k2 := 7) (by norm_num)
  by_cases hneg : (θ : ℤ) - S0 < 0
  · refine (Runs.iteT' (by rw [h35]; exact hneg) (Runs.prim (HExec.setc 29 0 A5 c4))).mono
      (by rw [cC_0]; omega) ?_
    rintro A6 c6 ⟨rfl, rfl⟩
    refine ⟨rfl, hfin _ ?_ (fun y hy => by simp [hy]) rfl⟩
    rw [if_pos hneg]; simp
  · refine (Runs.iteF' (by rw [h35]; exact hneg) (Runs.skip A5 c4)).mono (by omega) ?_
    rintro A6 c6 ⟨rfl, rfl⟩
    refine ⟨rfl, hfin _ ?_ (fun y hy => rfl) rfl⟩
    rw [if_neg hneg, hA5, St.setv_v, if_neg (by decide), hag24.1 29 (by decide) (by decide),
      e2 29 (by decide), e1 29 (by decide) (by decide)]
    exact h29

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS)

variable {w : ℕ} {E : Env}

attribute [local simp] iv_toInt

def partHS : HS := .seq slotHS (.seq (initHS aSIG 33 vN) (.seq (fyHS aSIG 33 vN)
  (.seq (initHS aRHO 34 vL) (fyHS aRHO 34 vL))))

lemma hv33 : ∀ y : Fin NV, 36 ≤ y.val → y ≠ 33 ∧ y ≠ vN := by decide
lemma hv34 : ∀ y : Fin NV, 36 ≤ y.val → y ≠ 34 ∧ y ≠ vL := by decide
lemma initS_wv : ∀ y : Fin NV, y.val < 36 → wvS (initHS aSIG 33 vN) y = false := by decide
lemma fyS_wv : ∀ y : Fin NV, y.val < 36 → wvS (fyHS aSIG 33 vN) y = false := by decide
lemma initR_wv : ∀ y : Fin NV, y.val < 36 → wvS (initHS aRHO 34 vL) y = false := by decide
lemma initS_wa : ∀ u, u ≠ aSIG → waS (initHS aSIG 33 vN) u = false := by decide
lemma fyS_wa : ∀ u, u ≠ aSIG → waS (fyHS aSIG 33 vN) u = false := by decide
lemma initR_wa : ∀ u, u ≠ aRHO → waS (initHS aRHO 34 vL) u = false := by decide
lemma fyR_wa : ∀ u, u ≠ aRHO → waS (fyHS aRHO 34 vL) u = false := by decide
lemma partHS_wv : ∀ y : Fin NV, y.val < 33 → wvS partHS y = false := by decide
lemma partHS_wa : ∀ u, u ≠ aSIG → u ≠ aRHO → waS partHS u = false := by decide
lemma partHS_we : weS partHS = false := by decide

theorem partHS_runs (A : St w) (c j k K n L : ℕ) (h21 : (A.v 21).toInt = j)
    (h30 : (A.v 30).toInt = k) (hK : (A.v vK).toInt = K) (hN : (A.v vN).toInt = n)
    (hL : (A.v vL).toInt = L) (hW1 : Win w ((j * K + k) * n + n))
    (hW2 : Win w ((j * K + k) * L + L)) :
    Runs E partHS A c (180 * (n + L) + 52) (fun A' c' =>
      c' = ((partL n L).run E.ω c).2 ∧
      (∀ i < n, (A'.a aSIG ((j * K + k) * n + i)).toInt = ((partL n L).run E.ω c).1.1.getD i 0) ∧
      (∀ i < L, (A'.a aRHO ((j * K + k) * L + i)).toInt = ((partL n L).run E.ω c).1.2.getD i 0) ∧
      (∀ l, (l < (j * K + k) * n ∨ (j * K + k) * n + n ≤ l) → A'.a aSIG l = A.a aSIG l) ∧
      (∀ l, (l < (j * K + k) * L ∨ (j * K + k) * L + L ≤ l) → A'.a aRHO l = A.a aRHO l)) := by
  have hs := slotHS_spec (w := w) (toZ A) j k K n L (by simpa using h21) (by simpa using h30)
    (by simpa using hK) (by simpa using hN) (by simpa using hL)
  set SB := (j * K + k) * n
  set RB := (j * K + k) * L
  rw [partL_run]
  refine Runs.seq' (Runs.frame (zrun slotHS A hs.1 c)) (fun A1 c1 h1 => ?_) (k1 := 4)
    (k2 := (n * 40 + 12) + ((n * 140 + 12) + ((L * 40 + 12) + (L * 140 + 12)))) (by nlinarith)
  obtain ⟨⟨hA1, rfl⟩, hfr1⟩ := h1
  have e1 : ∀ y : Fin NV, y ≠ 33 → y ≠ 34 → A1.v y = A.v y := fun y a b => hfr1.1 y (slotHS_wv y a b)
  have e1a : ∀ u, A1.a u = A.a u := fun u => hfr1.2.1 u (slotHS_wa u)
  have h33 : (A1.v 33).toInt = SB := by
    rw [hA1, emb_v, hs.2.1]; exact toInt_iv_nat (by positivity) (Win_lt (hW1.mono (by omega)))
  have h34 : (A1.v 34).toInt = RB := by
    rw [hA1, emb_v, hs.2.2.1]; exact toInt_iv_nat (by positivity) (Win_lt (hW2.mono (by omega)))
  have hN1 : (A1.v vN).toInt = n := by rw [e1 vN (by decide) (by decide)]; exact hN
  have hL1 : (A1.v vL).toInt = L := by rw [e1 vL (by decide) (by decide)]; exact hL
  -- init SIG
  refine Runs.seq' (Runs.frame (initHS_runs (E := E) aSIG 33 vN hv33 A1 c1 SB n h33 hN1 hW1))
    (fun A2 c2 h2 => ?_) le_rfl
  obtain ⟨⟨rfl, hS2, hO2⟩, hfr2⟩ := h2
  have e2 : ∀ y : Fin NV, y.val < 36 → A2.v y = A1.v y := fun y hy => hfr2.1 y (initS_wv y hy)
  have e2a : ∀ u, u ≠ aSIG → A2.a u = A1.a u := fun u hu => hfr2.2.1 u (initS_wa u hu)
  -- FY SIG
  refine Runs.seq' (Runs.frame (fyHS_runs (E := E) aSIG 33 vN hv33 A2 c2 SB n (idxL n)
    (by rw [e2 33 (by decide)]; exact h33) (by rw [e2 vN (by decide)]; exact hN1) hW1
    (idxL_length n) (fun i hi => by rw [hS2 i hi, idxL_getD n i hi])))
    (fun A3 c3 h3 => ?_) le_rfl
  obtain ⟨⟨rfl, hS3, hO3⟩, hfr3⟩ := h3
  have e3 : ∀ y : Fin NV, y.val < 36 → A3.v y = A2.v y := fun y hy => hfr3.1 y (fyS_wv y hy)
  have e3a : ∀ u, u ≠ aSIG → A3.a u = A2.a u := fun u hu => hfr3.2.1 u (fyS_wa u hu)
  have h34' : (A3.v 34).toInt = RB := by rw [e3 34 (by decide), e2 34 (by decide)]; exact h34
  have hL3 : (A3.v vL).toInt = L := by rw [e3 vL (by decide), e2 vL (by decide)]; exact hL1
  -- init RHO
  refine Runs.seq' (Runs.frame (initHS_runs (E := E) aRHO 34 vL hv34 A3 _ RB L h34' hL3 hW2))
    (fun A4 c4 h4 => ?_) le_rfl
  obtain ⟨⟨rfl, hR4, hO4⟩, hfr4⟩ := h4
  have e4 : ∀ y : Fin NV, y.val < 36 → A4.v y = A3.v y := fun y hy => hfr4.1 y (initR_wv y hy)
  have e4a : ∀ u, u ≠ aRHO → A4.a u = A3.a u := fun u hu => hfr4.2.1 u (initR_wa u hu)
  refine (Runs.frame (fyHS_runs (E := E) aRHO 34 vL hv34 A4 _ RB L (idxL L)
    (by rw [e4 34 (by decide)]; exact h34') (by rw [e4 vL (by decide)]; exact hL3) hW2
    (idxL_length L) (fun i hi => by rw [hR4 i hi, idxL_getD L i hi]))).mono le_rfl ?_
  rintro A5 c5 ⟨⟨rfl, hR5, hO5⟩, hfr5⟩
  have e5a : ∀ u, u ≠ aRHO → A5.a u = A4.a u := fun u hu => hfr5.2.1 u (fyR_wa u hu)
  refine ⟨rfl, fun i hi => ?_, hR5, fun l hl => ?_, fun l hl => ?_⟩
  · rw [e5a aSIG (by decide), e4a aSIG (by decide)]; exact hS3 i hi
  · rw [e5a aSIG (by decide), e4a aSIG (by decide), hO3 l hl, hO2 l hl, e1a]
  · rw [hO5 l hl, hO4 l hl, e3a aRHO (by decide), e2a aRHO (by decide), e1a]

lemma slot_lt {j K k k' n i : ℕ} (hk : k' < k) (hi : i < n) : (j * K + k') * n + i < (j * K + k) * n := by
  calc (j * K + k') * n + i < (j * K + k') * n + n := by omega
    _ = (j * K + k' + 1) * n := by ring
    _ ≤ (j * K + k) * n := Nat.mul_le_mul_right _ (by omega)

lemma slot_le {j K k n : ℕ} (hk : k ≤ K) : (j * K + k) * n ≤ (j * K + K) * n :=
  Nat.mul_le_mul_right _ (by omega)

lemma slot_ge {j K k n : ℕ} : (j * K) * n ≤ (j * K + k) * n := Nat.mul_le_mul_right _ (by omega)

abbrev dP : List ℤ × List ℤ := ([], [])

theorem partK_runs (A : St w) (c j K n L : ℕ) (h21 : (A.v 21).toInt = j)
    (hK : (A.v vK).toInt = K) (hN : (A.v vN).toInt = n) (hL : (A.v vL).toInt = L)
    (hW1 : Win w ((j * K + K) * n)) (hW2 : Win w ((j * K + K) * L)) :
    Runs E (forLoop 30 vK 31 32 partHS) A c (K * (180 * (n + L) + 59) + 12) (fun A' c' =>
      c' = (vrun (partL n L) E.ω K c).2 ∧
      (∀ k < K, ∀ i < n, (A'.a aSIG ((j * K + k) * n + i)).toInt =
        ((vrun (partL n L) E.ω K c).1.getD k dP).1.getD i 0) ∧
      (∀ k < K, ∀ i < L, (A'.a aRHO ((j * K + k) * L + i)).toInt =
        ((vrun (partL n L) E.ω K c).1.getD k dP).2.getD i 0) ∧
      (∀ l, (l < (j * K) * n ∨ (j * K + K) * n ≤ l) → A'.a aSIG l = A.a aSIG l) ∧
      (∀ l, (l < (j * K) * L ∨ (j * K + K) * L ≤ l) → A'.a aRHO l = A.a aRHO l) ∧
      (∀ y : Fin NV, y.val < 30 → A'.v y = A.v y) ∧
      (∀ u, u ≠ aSIG → u ≠ aRHO → A'.a u = A.a u) ∧ A'.e = A.e) := by
  have hKw : (K : ℤ) < 2 ^ (w - 1) := by
    rw [← hK]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  set s := partL n L
  let Inv : ℕ → St w → ℕ → Prop := fun k A' c' =>
    (∀ y : Fin NV, y.val < 30 → A'.v y = A.v y) ∧ (∀ u, u ≠ aSIG → u ≠ aRHO → A'.a u = A.a u) ∧
    A'.e = A.e ∧ ∃ pre : List (List ℤ × List ℤ), pre.length = k ∧
    (∀ k' < k, ∀ i < n, (A'.a aSIG ((j * K + k') * n + i)).toInt = (pre.getD k' dP).1.getD i 0) ∧
    (∀ k' < k, ∀ i < L, (A'.a aRHO ((j * K + k') * L + i)).toInt = (pre.getD k' dP).2.getD i 0) ∧
    vrun s E.ω K c = (pre ++ (vrun s E.ω (K - k) c').1, (vrun s E.ω (K - k) c').2) ∧
    (∀ l, (l < (j * K) * n ∨ (j * K + k) * n ≤ l) → A'.a aSIG l = A.a aSIG l) ∧
    (∀ l, (l < (j * K) * L ∨ (j * K + k) * L ≤ l) → A'.a aRHO l = A.a aRHO l)
  have H := forLoop_runs (E := E) 30 vK 31 32 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) partHS K (180 * (n + L) + 52) hKw Inv ?_ ?_ A c
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, [], rfl, fun k' hk' => absurd hk' (by omega),
      fun k' hk' => absurd hk' (by omega), by simp, fun _ _ => rfl, fun _ _ => rfl⟩ hK
  · refine H.mono (le_refl _) ?_
    rintro A' c' ⟨⟨hv, ha, he, pre, hlen, hS, hR, hrun, hOS, hOR⟩, -⟩
    simp only [Nat.sub_self] at hrun
    have e0 : vrun s E.ω 0 c' = ([], c') := rfl
    rw [e0, List.append_nil] at hrun
    rw [hrun]
    exact ⟨rfl, hS, hR, hOS, hOR, hv, ha, he⟩
  · rintro k A' c' x u hx ⟨hv, ha, he, rest⟩
    have hx30 : 30 ≤ x.val := by rcases hx with rfl | rfl | rfl <;> decide
    exact ⟨fun y hy => by rw [St.setv_v, if_neg (by rintro rfl; omega)]; exact hv y hy, ha, he, rest⟩
  · intro k hk A1 c1 ⟨hv, ha, he, pre, hlen, hS, hR, hrun, hOS, hOR⟩ hi hone hn
    have hW1' : Win w ((j * K + k) * n + n) :=
      hW1.mono (by have := slot_le (j := j) (n := n) (show k + 1 ≤ K by omega); nlinarith)
    have hW2' : Win w ((j * K + k) * L + L) :=
      hW2.mono (by have := slot_le (j := j) (n := L) (show k + 1 ≤ K by omega); nlinarith)
    refine (Runs.frame (partHS_runs (E := E) A1 c1 j k K n L
      (by rw [hv 21 (by decide)]; exact h21) hi (by rw [hn]) (by rw [hv vN (by decide)]; exact hN)
      (by rw [hv vL (by decide)]; exact hL) hW1' hW2')).mono le_rfl ?_
    rintro A2 c2 ⟨⟨rfl, hS2, hR2, hO2S, hO2R⟩, hfr2⟩
    have e2 : ∀ y : Fin NV, y.val < 33 → A2.v y = A1.v y := fun y hy => hfr2.1 y (partHS_wv y hy)
    have hK1 : K - k = (K - (k + 1)) + 1 := by omega
    refine ⟨⟨fun y hy => by rw [e2 y (by omega)]; exact hv y hy,
      fun u h1 h2 => by rw [hfr2.2.1 u (partHS_wa u h1 h2)]; exact ha u h1 h2,
      by rw [hfr2.2.2 partHS_we]; exact he, pre ++ [(s.run E.ω c1).1], by simp [hlen],
      fun k' hk' i hi' => ?_, fun k' hk' i hi' => ?_, ?_, fun l hl => ?_, fun l hl => ?_⟩,
      e2 30 (by decide), e2 vK (by decide), e2 32 (by decide)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
      · rw [hO2S _ (Or.inl (slot_lt hlt hi')), hS k' hlt i hi', List.getD_append _ _ _ _ (by omega)]
      · subst heq
        rw [hS2 i hi', List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
      · rw [hO2R _ (Or.inl (slot_lt hlt hi')), hR k' hlt i hi', List.getD_append _ _ _ _ (by omega)]
      · subst heq
        rw [hR2 i hi', List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
    · rw [hrun, hK1]
      simp only [vrun, List.append_assoc, List.singleton_append]; rfl
    · have := slot_ge (j := j) (K := K) (k := k) (n := n)
      rw [hO2S l (by rcases hl with h | h; · left; omega
                     · right; have : (j * K + (k + 1)) * n = (j * K + k) * n + n := by ring
                       omega)]
      exact hOS l (by rcases hl with h | h; · left; exact h
                      · right; have : (j * K + (k + 1)) * n = (j * K + k) * n + n := by ring
                        omega)
    · have := slot_ge (j := j) (K := K) (k := k) (n := L)
      rw [hO2R l (by rcases hl with h | h; · left; omega
                     · right; have : (j * K + (k + 1)) * L = (j * K + k) * L + L := by ring
                       omega)]
      exact hOR l (by rcases hl with h | h; · left; exact h
                      · right; have : (j * K + (k + 1)) * L = (j * K + k) * L + L := by ring
                        omega)

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg)

attribute [local simp] iv_toInt

lemma getD_mapZ (l : List ℕ) (i : ℕ) : (l.map fun p => (p : ℤ)).getD i 0 = ((l.getD i 0 : ℕ) : ℤ) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp_all

section X
variable (X : PCtx)

lemma X_bso_len (hG : X.Good) : X.bso.length = X.n := by
  simp only [PCtx.bso]
  rw [Finset.length_sort, List.toFinset_card_of_nodup hG.1.bs_nodup, hG.1.bs_length]

lemma spr_facts (hG : X.Good) {A : St X.w} (h : X.S_pr A) :
    (A.v vN).toInt = X.n ∧ (A.v vL).toInt = X.L ∧ (A.v vK).toInt = X.K ∧ (A.v vJ).toInt = X.J ∧
    (A.v vNA).toInt = X.cfg.NA X.n ∧ (A.v vTH).toInt = theta X.n ∧
    (A.v vNP).toInt = (primesIn X.Rp).length ∧
    (∀ i < X.n, (A.a aAS i).toInt = X.as.getD i 0) ∧
    (∀ i < X.n, (A.a aBSO i).toInt = X.bso.getD i 0) ∧ X.MKok A ∧
    (∀ i < (primesIn X.Rp).length, (A.a aPRL i).toInt = (((primesIn X.Rp).getD i 0 : ℕ) : ℤ)) := by
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, h16⟩,
    h17, h18, h19⟩, h20, h21⟩ := h
  refine ⟨h1, h8, h11, h12, h13, h15, h20, fun i hi => ?_, fun i hi => ?_, h19, fun i hi => ?_⟩
  · have := h3 i hi; simpa using this
  · have := h17 i (by rw [X_bso_len X hG]; exact hi); simpa using this
  · have := h21 i (by simpa using hi)
    simp only [Nat.zero_add] at this
    rw [this, getD_mapZ]

lemma X_ab (hG : X.Good) :
    (∀ i < X.n, 4 * |X.as.getD i 0| < 2 ^ X.w) ∧ (∀ i < X.n, 4 * |X.bso.getD i 0| < 2 ^ X.w) := by
  have hl := X_bso_len X hG
  obtain ⟨hL, hW, -⟩ := hG
  have h1 : (8 * X.H * (X.n + 2) ^ X.kp : ℤ) < 2 ^ (X.w - 2) := by exact_mod_cast hW.2.1
  have h2 : (2 : ℤ) ^ (X.w - 2) ≤ 2 ^ X.w := pow_le_pow_right₀ (by norm_num) (by omega)
  have hH : (0 : ℤ) ≤ X.H * (X.n + 2) ^ X.kp := by positivity
  have key : ∀ a ∈ X.as ++ X.bs, 4 * |a| < 2 ^ X.w := by
    intro a ha
    have hb : |a| ≤ X.H * ((X.n : ℤ) + 2) ^ X.kp := by
      rcases List.mem_append.mp ha with h | h
      · exact hL.as_bounded a h
      · exact hL.bs_bounded a h
    nlinarith
  refine ⟨fun i hi => key _ (List.mem_append_left _ ?_), fun i hi => key _ (List.mem_append_right _ ?_)⟩
  · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]
    have := List.getElem_mem (l := X.bso) (n := i) (by rw [hl]; exact hi)
    simp only [PCtx.bso, Finset.mem_sort, List.mem_toFinset] at this
    exact this

/-- The pass data of slot `(j, k)` with parts `pt` and prime `p`. -/
noncomputable def pdOf (j k p : ℕ) (pt : List ℤ × List ℤ) : PD :=
  ⟨⟨X.as, X.bso, pt.1, pt.2, X.Rl.toFinset, X.bs.toFinset, X.n, X.L, p⟩,
    (j * X.K + k) * X.n, (j * X.K + k) * X.L, X.L * (2 * X.Rp), bigI X.cfg X.n⟩

lemma pdOf_good (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (j k p : ℕ) (pt : List ℤ × List ℤ)
    (hj : j < X.J) (hk : k < X.K) (hp : p ∈ primesIn X.Rp) (h1 : pt.1.Perm (idxL X.n))
    (h2 : pt.2.Perm (idxL X.L)) : (pdOf X j k p pt).Good X.w := by
  have hn : 1 ≤ X.n := by omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bigI_facts X.cfg X.n hn hG.2.2.1 hG.2.2.2.1
  have hpm := primesIn_mem X.Rp hp
  have hR8 := Rp_ge X.cfg X.n hn
  have hab := X_ab X hG
  have hjk : j * X.K + k + 1 ≤ X.J * X.K := by
    have : (j + 1) * X.K ≤ X.J * X.K := Nat.mul_le_mul_right _ hj
    nlinarith
  have hR8' : 8 ≤ X.Rp := hR8
  have hp0 : 0 < p := by omega
  have hpl : p ≤ 2 * X.Rp := by omega
  have hok : (pdOf X j k p pt).D.Ok :=
    ⟨rfl, hG.1.as_nodup, X_bso_len X hG, by show X.bso.Nodup; simp only [PCtx.bso]; exact Finset.sort_nodup _ _,
      by show X.bso.toFinset = X.bs.toFinset; simp only [PCtx.bso]; exact Finset.sort_toFinset _ _,
      h1, h2, X.cfg.L_pos X.n, hp0⟩
  refine ⟨hok, hG.2.1.1, hG.2.1.2.2.1.mono (Nat.le_add_right _ _), ?_, ?_, b4, ?_, b1, hab.1, hab.2⟩
  · show (j * X.K + k) * X.n + X.n ≤ bigI X.cfg X.n
    have : (j * X.K + k) * X.n + X.n = (j * X.K + k + 1) * X.n := by ring
    rw [this]
    exact (Nat.mul_le_mul_right _ hjk).trans b2
  · show (j * X.K + k) * X.L + X.L ≤ bigI X.cfg X.n
    have : (j * X.K + k) * X.L + X.L = (j * X.K + k + 1) * X.L := by ring
    rw [this]
    exact (Nat.mul_le_mul_right _ hjk).trans b3
  · show X.L * p ≤ X.L * (2 * X.Rp)
    exact Nat.mul_le_mul_left _ hpl

end X

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg)

attribute [local simp] iv_toInt

lemma ite_ball_succ (f : ℕ → Prop) [DecidablePred f] (k : ℕ) :
    (if f k then (if ∀ k' < k, f k' then (-1 : ℤ) else 0) else 0) =
      if ∀ k' < k + 1, f k' then -1 else 0 := by
  by_cases h : f k
  · by_cases h2 : ∀ k' < k, f k'
    · rw [if_pos h, if_pos h2, if_pos]
      intro k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h3 | rfl
      exacts [h2 k' h3, h]
    · rw [if_pos h, if_neg h2, if_neg]
      exact fun h3 => h2 fun k' hk' => h3 k' (by omega)
  · rw [if_neg h, if_neg]
    exact fun h3 => h (h3 k (by omega))

section X
variable (X : PCtx)

def CK (j p : ℕ) (pts : List (List ℤ × List ℤ)) (A : St X.w) : Prop :=
  (A.v 21).toInt = j ∧ (A.v vK).toInt = X.K ∧ (A.v vN).toInt = X.n ∧ (A.v vL).toInt = X.L ∧
    (A.v 28).toInt = p ∧ (A.v vTH).toInt = theta X.n ∧
    (∀ i < X.n, (A.a aAS i).toInt = X.as.getD i 0) ∧
    (∀ i < X.n, (A.a aBSO i).toInt = X.bso.getD i 0) ∧ X.MKok A ∧
    (∀ k < X.K, ∀ t < X.n, (A.a aSIG ((j * X.K + k) * X.n + t)).toInt = (pts.getD k dP).1.getD t 0) ∧
    (∀ k < X.K, ∀ t < X.L, (A.a aRHO ((j * X.K + k) * X.L + t)).toInt = (pts.getD k dP).2.getD t 0)

noncomputable def sqL (p : ℕ) (pt : List ℤ × List ℤ) : ℕ :=
  squaredLoad X.bs.toFinset X.Rl.toFinset p
    (fun a : X.as.toFinset => labelOf X.L (X.cfg.L_pos X.n) (valsOf X.as pt.1) pt.2 a.1)

theorem chkK_runs {E : Env} (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (j p : ℕ)
    (pts : List (List ℤ × List ℤ)) (hj : j < X.J) (hp : p ∈ primesIn X.Rp)
    (hpts : ∀ k < X.K, (pts.getD k dP).1.Perm (idxL X.n) ∧ (pts.getD k dP).2.Perm (idxL X.L))
    (A : St X.w) (c : ℕ) (hC : CK X j p pts A)
    (hCNT : ∀ x < X.L * (2 * X.Rp), (A.a aCNT x).toInt = 0) (h29 : (A.v 29).toInt = -1) :
    Runs E (forLoop 30 vK 31 32 chkHS) A c (X.K * (400 * (X.n + 1) ^ 2 + 7) + 12)
      (fun A' c' => c' = c ∧ (∀ x < X.L * (2 * X.Rp), (A'.a aCNT x).toInt = 0) ∧
        (A'.v 29).toInt = (if ∀ k < X.K, sqL X p (pts.getD k dP) ≤ theta X.n then -1 else 0) ∧
        (∀ y : Fin NV, y.val < 29 → A'.v y = A.v y) ∧ (∀ u, u ≠ aCNT → A'.a u = A.a u)) := by
  have hKw : (X.K : ℤ) < 2 ^ (X.w - 1) := by
    rw [← hC.2.1]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  let Inv : ℕ → St X.w → ℕ → Prop := fun k A' c' => c' = c ∧
    (∀ x < X.L * (2 * X.Rp), (A'.a aCNT x).toInt = 0) ∧
    (A'.v 29).toInt = (if ∀ k' < k, sqL X p (pts.getD k' dP) ≤ theta X.n then -1 else 0) ∧
    (∀ y : Fin NV, y.val < 29 → A'.v y = A.v y) ∧ (∀ u, u ≠ aCNT → A'.a u = A.a u)
  have H := forLoop_runs (E := E) 30 vK 31 32 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) chkHS X.K (400 * (X.n + 1) ^ 2) hKw Inv ?_ ?_ A c
    ⟨rfl, hCNT, by rw [if_pos (fun k' hk' => absurd hk' (Nat.not_lt_zero _))]; exact h29,
      fun _ _ => rfl, fun _ _ => rfl⟩ hC.2.1
  · exact H.mono le_rfl (fun A' c' h => h.1)
  · rintro k A' c' x u hx ⟨h1, h2, h3, h4, h5⟩
    have hx30 : 30 ≤ x.val := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨h1, h2, ?_, fun y hy => ?_, h5⟩
    · rw [St.setv_v, if_neg (by rintro h; rw [← h] at hx30; exact absurd hx30 (by decide))]; exact h3
    · rw [St.setv_v, if_neg (by rintro rfl; omega)]; exact h4 y hy
  · intro k hk A1 c1 ⟨h1, h2, h3, h4, h5⟩ hi hone hn
    subst h1
    obtain ⟨c21, cK, cN, cL, c28, cTH, cAS, cBSO, cMK, cSIG, cRHO⟩ := hC
    have hP := pdOf_good X hG hn0 j k p (pts.getD k dP) hj hk hp (hpts k hk).1 (hpts k hk).2
    obtain ⟨b1, -, -, -, b5, -⟩ := bigI_facts X.cfg X.n (by omega) hG.2.2.1 hG.2.2.2.1
    refine (chkHS_runs (E := E) (pdOf X j k p (pts.getD k dP)) hP (theta X.n) j k X.K _ A1 c1
      rfl rfl (by rw [h4 21 (by decide)]; exact c21) hi (by rw [h4 vK (by decide)]; exact cK)
      (by rw [h4 vN (by decide)]; exact cN) (by rw [h4 vL (by decide)]; exact cL)
      (by rw [h4 28 (by decide)]; exact c28)
      (fun i hi => by rw [h5 aAS (by decide)]; exact cAS i hi)
      (fun i hi => by rw [h5 aBSO (by decide)]; exact cBSO i hi)
      (fun ia ib ha hb => by rw [h5 aMK (by decide)]; exact cMK ia ib ha hb)
      (fun t ht => by rw [h5 aSIG (by decide)]; exact cSIG k hk t ht)
      (fun t ht => by rw [h5 aRHO (by decide)]; exact cRHO k hk t ht)
      (by rw [h4 vTH (by decide)]; exact cTH) b5 h2 h3).mono le_rfl ?_
    rintro A2 c2 ⟨rfl, g2, g3, g4, g5⟩
    refine ⟨⟨rfl, g2, ?_, fun y hy => ?_, fun u hu => by rw [g5 u hu]; exact h5 u hu⟩,
      g4 30 (by decide) (by decide), g4 vK (by decide) (by decide), g4 32 (by decide) (by decide)⟩
    · rw [g3]; exact ite_ball_succ (fun k' => sqL X p (pts.getD k' dP) ≤ theta X.n) k
    · rw [g4 y (by omega) (fun h => by rw [h] at hy; exact absurd hy (by decide))]; exact h4 y hy

end X

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg)

attribute [local simp] iv_toInt

lemma vrun_mem {β : Type} (s : Sampler β) (ω : Coins) (d : β) : ∀ (K c k : ℕ), k < K →
    ∃ c', (vrun s ω K c).1.getD k d = (s.run ω c').1
  | 0, c, k, h => absurd h (Nat.not_lt_zero _)
  | K + 1, c, 0, h => ⟨c, rfl⟩
  | K + 1, c, k + 1, h => by
    obtain ⟨c', hc⟩ := vrun_mem s ω d K (s.run ω c).2 k (by omega)
    exact ⟨c', by simpa [vrun] using hc⟩

lemma partL_perm (n L : ℕ) (ω : Coins) (c : ℕ) :
    ((partL n L).run ω c).1.1.Perm (idxL n) ∧ ((partL n L).run ω c).1.2.Perm (idxL L) := by
  rw [partL_run]; exact ⟨fy_perm ω _ _ _ _, fy_perm ω _ _ _ _⟩

def attHS : HS := .seq (.coin 27 vNP) (.seq (.aget 28 aPRL 27) (.seq (forLoop 30 vK 31 32 partHS)
  (.seq (.setc 29 (-1)) (forLoop 30 vK 31 32 chkHS))))

lemma att_cost (K n L : ℕ) : 1 + (30 + ((K * (180 * (n + L) + 59) + 12) +
    (6 + (K * (400 * (n + 1) ^ 2 + 7) + 12)))) ≤ 700 * (K * ((n + 1) ^ 2 + L) + 1) := by
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : n ≤ (n + 1) ^ 2 := by nlinarith
  have h3 : K * (180 * (n + L) + 59) + K * (400 * (n + 1) ^ 2 + 7) ≤
      K * (700 * ((n + 1) ^ 2 + L)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

section X
variable (X : PCtx)

lemma okL_iff (r : AttL X.K) (pts : List (List ℤ × List ℤ))
    (hr : ∀ k : Fin X.K, r.2 k = pts.getD k dP) :
    X.okL r ↔ ∀ k < X.K, sqL X r.1 (pts.getD k dP) ≤ theta X.n := by
  constructor
  · intro h k hk
    have := h ⟨k, hk⟩
    simp only [convA] at this
    rw [hr] at this; exact this
  · intro h k
    show squaredLoad _ _ _ _ ≤ _
    simp only [convA]; rw [hr]; exact h k k.2

theorem attHS_runs (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (j : ℕ) (hj : j < X.J)
    (A : St X.w) (c : ℕ) (hpr : X.S_pr A) (h21 : (A.v 21).toInt = j)
    (hCNT : ∀ x < X.L * (2 * X.Rp), (A.a aCNT x).toInt = 0) :
    Runs X.E attHS A c (700 * (X.K * ((X.n + 1) ^ 2 + X.L) + 1)) (fun A' c' =>
      c' = ((attemptL X.n X.Rp X.K X.L).run X.ω c).2 ∧
      (∀ x < X.L * (2 * X.Rp), (A'.a aCNT x).toInt = 0) ∧
      (A'.v 28).toInt = ((attemptL X.n X.Rp X.K X.L).run X.ω c).1.1 ∧
      (∀ k : Fin X.K,
        ALo A' aSIG ((j * X.K + k) * X.n) ((((attemptL X.n X.Rp X.K X.L).run X.ω c).1.2 k).1) ∧
        ALo A' aRHO ((j * X.K + k) * X.L) ((((attemptL X.n X.Rp X.K X.L).run X.ω c).1.2 k).2)) ∧
      (((A'.v 29).toInt = -1 ∧ X.okL ((attemptL X.n X.Rp X.K X.L).run X.ω c).1) ∨
        ((A'.v 29).toInt = 0 ∧ ¬ X.okL ((attemptL X.n X.Rp X.K X.L).run X.ω c).1)) ∧
      (∀ y : Fin NV, y.val < 27 → A'.v y = A.v y) ∧
      (∀ u, u ≠ aSIG → u ≠ aRHO → u ≠ aCNT → A'.a u = A.a u) ∧
      (∀ l, (l < (j * X.K) * X.n ∨ (j * X.K + X.K) * X.n ≤ l) → A'.a aSIG l = A.a aSIG l) ∧
      (∀ l, (l < (j * X.K) * X.L ∨ (j * X.K + X.K) * X.L ≤ l) → A'.a aRHO l = A.a aRHO l) ∧
      A'.e = A.e) := by
  have hn : 1 ≤ X.n := by omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bigI_facts X.cfg X.n hn hG.2.2.1 hG.2.2.2.1
  have hW : Win X.w (bigI X.cfg X.n) := hG.2.1.2.2.1.mono (Nat.le_add_right _ _)
  have hw16 : 16 ≤ X.w := hG.2.1.1
  obtain ⟨fN, fL, fK, fJ, fNA, fTH, fNP, fAS, fBSO, fMK, fPRL⟩ := spr_facts X hG hpr
  have hR8 : 8 ≤ X.Rp := Rp_ge X.cfg X.n hn
  set NP := (primesIn X.Rp).length with hNP
  have hNP0 : 0 < NP := primesIn_ne X.Rp (by omega)
  have hNPR : NP ≤ X.Rp := by
    simp only [hNP, primesIn]
    exact (List.length_filter_le _ _).trans (by simp)
  have hNPw : (NP : ℤ) < 2 ^ (X.w - 1) := by
    rw [← fNP]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  have hNPn : (A.v vNP).toNat = NP := by
    have : A.v vNP = iv X.w (NP : ℤ) := by rw [← iv_toInt (A.v vNP), fNP]
    rw [this, toNat_iv (by positivity)]
    · simp
    · have : (2 : ℤ) ^ (X.w - 1) ≤ 2 ^ X.w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)
      omega
  set v := draw (X.ω c) NP with hvdef
  have hvlt : v < NP := draw_lt _ hNP0
  set A1 := A.setv 27 (cval X.E c (A.v vNP)) with hA1
  have h27 : (A1.v 27).toInt = v := by
    simp only [hA1, St.setv_v, if_true, cval, hNPn]
    change (BitVec.ofNat X.w v).toInt = v
    rw [nv_ofNat']
    exact toInt_iv_nat (by positivity) (by have : (v : ℤ) < NP := by exact_mod_cast hvlt
                                           linarith)
  have hn27 : A1.nat 27 = v := by simp [St.nat, h27]
  have hvB : v ≤ bigI X.cfg X.n := by
    have b7' : 2 * X.Rp ≤ bigI X.cfg X.n := b7
    exact (hvlt.le.trans hNPR).trans (by omega)
  have hW27 : Win X.w (A1.nat 27) := hW.mono (by rw [hn27]; exact hvB)
  set A2 := A1.setv 28 (A1.a aPRL (A1.nat 27)) with hA2
  set p := (primesIn X.Rp).getD v 0 with hpdef
  have h28 : (A2.v 28).toInt = p := by
    simp only [hA2, St.setv_v, if_true]
    show (A1.a aPRL (A1.nat 27)).toInt = p
    rw [hn27]; exact fPRL v hvlt
  have hpm : p ∈ primesIn X.Rp := by
    rw [hpdef, List.getD_eq_getElem _ _ hvlt]; exact List.getElem_mem _
  have e2 : ∀ y : Fin NV, y.val < 27 → A2.v y = A.v y := by
    intro y hy
    simp only [hA2, hA1, St.setv_v]
    rw [if_neg (by rintro rfl; exact absurd hy (by decide)),
      if_neg (by rintro rfl; exact absurd hy (by decide))]
  have e2a : A2.a = A.a := rfl
  have hjK : (j * X.K + X.K) = (j + 1) * X.K := by ring
  have hJK : (j + 1) * X.K ≤ X.J * X.K := Nat.mul_le_mul_right _ hj
  have hW1 : Win X.w ((j * X.K + X.K) * X.n) :=
    hW.mono (by rw [hjK]; exact (Nat.mul_le_mul_right _ hJK).trans b2)
  have hW2 : Win X.w ((j * X.K + X.K) * X.L) :=
    hW.mono (by rw [hjK]; exact (Nat.mul_le_mul_right _ hJK).trans b3)
  have hrun := attemptL_run X.n X.Rp X.K X.L X.ω c
  obtain ⟨hv2, hv1⟩ := vecS_run (partL X.n X.L) X.ω dP X.K (c + 1)
  set pts := (vrun (partL X.n X.L) X.ω X.K (c + 1)).1 with hpts
  have hpp : ∀ k < X.K, (pts.getD k dP).1.Perm (idxL X.n) ∧ (pts.getD k dP).2.Perm (idxL X.L) := by
    intro k hk
    obtain ⟨c', hc'⟩ := vrun_mem (partL X.n X.L) X.ω dP X.K (c + 1) k hk
    rw [hpts, hc']; exact partL_perm _ _ _ _
  unfold attHS
  refine Runs.step' (HExec.coin 27 vNP A c) (Runs.step' (HExec.aget 28 aPRL 27 A1 (c + 1)
    (by rw [h27]; positivity) hW27) (Runs.seq' (partK_runs (E := X.E) A2 (c + 1) j X.K X.n X.L
    (by rw [e2 21 (by decide)]; exact h21) (by rw [e2 vK (by decide)]; exact fK)
    (by rw [e2 vN (by decide)]; exact fN) (by rw [e2 vL (by decide)]; exact fL) hW1 hW2)
    (fun A3 c3 h3 => ?_) (k2 := 6 + (X.K * (400 * (X.n + 1) ^ 2 + 7) + 12)) le_rfl)
    (le_refl _)) ?_
  rotate_left
  · have := att_cost X.K X.n X.L; have := cA_le aPRL; omega
  obtain ⟨hc3, hS3, hR3, hOS3, hOR3, hv3, ha3, he3⟩ := h3
  set A4 := A3.setv 29 (BitVec.ofInt X.w (-1)) with hA4
  have e4 : ∀ y : Fin NV, y ≠ 29 → A4.v y = A3.v y := fun y hy => by simp [hA4, hy]
  have h294 : (A4.v 29).toInt = -1 := by
    simp only [hA4, St.setv_v, if_true]
    have : (0 : ℤ) < 2 ^ (X.w - 1) := by positivity
    exact toInt_iv' (by omega) (by linarith) (by linarith)
  have ev : ∀ y : Fin NV, y.val < 27 → A4.v y = A.v y := fun y hy => by
    rw [e4 y (by rintro rfl; exact absurd hy (by decide)), hv3 y (by omega), e2 y hy]
  have ea : ∀ u, u ≠ aSIG → u ≠ aRHO → A4.a u = A.a u := fun u h1 h2 => by
    simp only [hA4, St.setv_a]; rw [ha3 u h1 h2, e2a]
  have hCK : CK X j p pts A4 := by
    refine ⟨by rw [ev 21 (by decide)]; exact h21, by rw [ev vK (by decide)]; exact fK,
      by rw [ev vN (by decide)]; exact fN, by rw [ev vL (by decide)]; exact fL,
      by rw [e4 28 (by decide), hv3 28 (by decide)]; exact h28,
      by rw [ev vTH (by decide)]; exact fTH,
      fun i hi => by rw [ea aAS (by decide) (by decide)]; exact fAS i hi,
      fun i hi => by rw [ea aBSO (by decide) (by decide)]; exact fBSO i hi,
      fun ia ib ha hb => by rw [ea aMK (by decide) (by decide)]; exact fMK ia ib ha hb,
      fun k hk t ht => ?_, fun k hk t ht => ?_⟩
    · simp only [hA4, St.setv_a]; exact hS3 k hk t ht
    · simp only [hA4, St.setv_a]; exact hR3 k hk t ht
  refine Runs.step' (HExec.setc 29 (-1) A3 c3) ((Runs.frame (chkK_runs X (E := X.E) hG hn0 j p pts
    hj hpm hpp A4 c3 hCK (fun x hx => by rw [ea aCNT (by decide) (by decide)]; exact hCNT x hx)
    h294)).mono le_rfl ?_) (by rw [cC_m1])
  rintro A5 c5 ⟨⟨rfl, g2, g3, g4, g5⟩, hfr5⟩
  have hr1 : ((attemptL X.n X.Rp X.K X.L).run X.ω c).1.1 = p := by rw [hrun]
  have hr2 : ∀ k : Fin X.K, ((attemptL X.n X.Rp X.K X.L).run X.ω c).1.2 k = pts.getD k dP := by
    intro k; rw [hrun]; exact hv1 k
  have hok := okL_iff X ((attemptL X.n X.Rp X.K X.L).run X.ω c).1 pts hr2
  rw [hr1] at hok
  have e5 : ∀ y : Fin NV, y.val < 27 → A5.v y = A.v y := fun y hy => by
    rw [g4 y (by omega), ev y hy]
  have e5a : ∀ u, u ≠ aSIG → u ≠ aRHO → u ≠ aCNT → A5.a u = A.a u := fun u h1 h2 h3 => by
    rw [g5 u h3, ea u h1 h2]
  have s5 : A5.a aSIG = A3.a aSIG := by rw [g5 aSIG (by decide)]; rfl
  have r5 : A5.a aRHO = A3.a aRHO := by rw [g5 aRHO (by decide)]; rfl
  refine ⟨by rw [hc3, hrun, hv2]; rfl, g2, by rw [g4 28 (by decide), e4 28 (by decide),
    hv3 28 (by decide), h28, hr1], fun k => ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_, e5, e5a,
    fun l hl => by rw [s5, hOS3 l hl, e2a], fun l hl => by rw [r5, hOR3 l hl, e2a], ?_⟩
  · rw [hr2] at hi ⊢
    rw [s5, hS3 k k.2 i (by rw [(hpp k k.2).1.length_eq, idxL_length] at hi; exact hi)]; rfl
  · rw [hr2] at hi ⊢
    rw [r5, hR3 k k.2 i (by rw [(hpp k k.2).2.length_eq, idxL_length] at hi; exact hi)]; rfl
  · rw [g3]
    by_cases h : ∀ k < X.K, sqL X p (pts.getD k dP) ≤ theta X.n
    · left; exact ⟨if_pos h, hok.mpr h⟩
    · right; exact ⟨if_neg h, fun h' => h (hok.mp h')⟩
  · rw [hfr5.2.2 (by decide)]; simp only [hA4, St.setv_e]; exact he3
end X

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg retry seqOpt)

attribute [local simp] iv_toInt

lemma vt_sub {w : ℕ} (a b : BitVec w) (x y : ℤ) (ha : a.toInt = x) (hb : b.toInt = y)
    (hw : 0 < w) (h1 : -(2 ^ (w - 1) : ℤ) ≤ x - y) (h2 : x - y < 2 ^ (w - 1)) :
    (a - b).toInt = x - y := by
  rw [← iv_toInt a, ← iv_toInt b, ha, hb, ← iv_sub]; exact toInt_iv' hw h1 h2

lemma vt_add {w : ℕ} (a b : BitVec w) (x y : ℤ) (ha : a.toInt = x) (hb : b.toInt = y)
    (hw : 0 < w) (h1 : -(2 ^ (w - 1) : ℤ) ≤ x + y) (h2 : x + y < 2 ^ (w - 1)) :
    (a + b).toInt = x + y := by
  rw [← iv_toInt a, ← iv_toInt b, ha, hb, ← iv_add]; exact toInt_iv' hw h1 h2

lemma vt_c {w : ℕ} (hw : 16 ≤ w) (k : ℤ) (h1 : -2 ≤ k) (h2 : k ≤ 2) :
    (BitVec.ofInt w k).toInt = k := by
  have : (2 : ℤ) ^ 15 ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact toInt_iv' (by omega) (by linarith) (by linarith)

lemma sv {w : ℕ} (A : St w) (x y : Fin NV) (u : BitVec w) (h : y ≠ x) :
    (A.setv x u).v y = A.v y := by rw [St.setv_v, if_neg h]

lemma cC_1 : cC 1 ≤ 10 := by decide

def okBr : HS := .seq (.aset aPJ 21 28) (.setc 25 0)
def nokBr : HS := .seq (.setc 35 1) (.add 24 24 35)
def failBr : HS := .seq (.setc vFAIL (-1)) (.setc 25 0)
def retBody : HS := .seq (.sub 26 24 vNA) (.ite 26 (.seq attHS (.ite 29 okBr nokBr)) failBr)
def runJ : HS := .seq (.setc 24 0) (.seq (.setc 25 (-1)) (.loop 25 retBody))

section X
variable (X : PCtx)

lemma J_bigI : X.J ≤ bigI X.cfg X.n := by
  have h := J_le X.cfg X.n
  unfold bigI
  refine h.trans (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) (Nat.le_self_pow (by norm_num) _))

def Cm (j : ℕ) (A0 A : St X.w) : Prop :=
  (∀ y : Fin NV, y.val < 24 → y ≠ vFAIL → A.v y = A0.v y) ∧
    (∀ u : Fin NA, u.val < 7 → A.a u = A0.a u) ∧ A.e = A0.e ∧
    (∀ x < X.L * (2 * X.Rp), (A.a aCNT x).toInt = 0) ∧
    (∀ l, l ≠ j → A.a aPJ l = A0.a aPJ l) ∧
    (∀ l, (l < (j * X.K) * X.n ∨ (j * X.K + X.K) * X.n ≤ l) → A.a aSIG l = A0.a aSIG l) ∧
    (∀ l, (l < (j * X.K) * X.L ∨ (j * X.K + X.K) * X.L ≤ l) → A.a aRHO l = A0.a aRHO l)

def Slot (j : ℕ) (A : St X.w) (x : AttL X.K) : Prop :=
  (A.a aPJ j).toInt = x.1 ∧ ∀ k : Fin X.K,
    ALo A aSIG ((j * X.K + k) * X.n) (x.2 k).1 ∧ ALo A aRHO ((j * X.K + k) * X.L) (x.2 k).2

noncomputable def Rt (c : ℕ) (m : ℕ) : Option (AttL X.K) × ℕ :=
  (retry (attemptL X.n X.Rp X.K X.L) X.okL m).run X.ω c

def RInv (j : ℕ) (A0 : St X.w) (c0 : ℕ) (A : St X.w) (c : ℕ) : Prop :=
  Cm X j A0 A ∧
  (((A.v 25).toInt = -1 ∧ (A.v vFAIL).toInt = 0 ∧ ∃ m : ℕ, (A.v 24).toInt = m ∧
      m ≤ X.cfg.NA X.n ∧ Rt X c0 (X.cfg.NA X.n) = Rt X c (X.cfg.NA X.n - m)) ∨
    ((A.v 25).toInt = 0 ∧ (A.v vFAIL).toInt = 0 ∧ ∃ x, Rt X c0 (X.cfg.NA X.n) = (some x, c) ∧
      Slot X j A x) ∨
    ((A.v 25).toInt = 0 ∧ (A.v vFAIL).toInt = -1 ∧ Rt X c0 (X.cfg.NA X.n) = (none, c)))

def rmu (A : St X.w) : ℕ := if (A.v 25).toInt < 0 then X.cfg.NA X.n + 1 - (A.v 24).toInt.toNat else 0

def YN : ℕ := if X.cfg.NA X.n = 0 then 0 else 700 * (X.K * ((X.n + 1) ^ 2 + X.L) + 1)

lemma alo_congr {w : ℕ} {A A' : St w} {t : Fin NA} (h : A'.a t = A.a t) (off : ℕ) (l : List ℤ) :
    ALo A' t off l ↔ ALo A t off l := by unfold ALo; rw [h]

theorem retBody_step (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (j : ℕ) (hj : j < X.J)
    (A0 : St X.w) (c0 : ℕ) (hpr : X.S_pr A0) (h21 : (A0.v 21).toInt = j)
    (A : St X.w) (c : ℕ) (hI : RInv X j A0 c0 A c) (hst : (A.v 25).toInt < 0) :
    Runs X.E retBody A c (YN X + 60) (fun A' c' => RInv X j A0 c0 A' c' ∧ rmu X A' < rmu X A) := by
  obtain ⟨hC, ⟨hst1, hF, m, h24, hmN, hR⟩ | ⟨hst2, -⟩ | ⟨hst3, -⟩⟩ := hI
  rotate_left
  · rw [hst2] at hst; exact absurd hst (by norm_num)
  · rw [hst3] at hst; exact absurd hst (by norm_num)
  obtain ⟨Cv, Ca, Ce, CC, CP, CS, CR⟩ := hC
  have hprA : X.S_pr A := S_pr_frame X hpr ⟨fun y h1 h2 => Cv y (by omega) h2, Ca, Ce⟩
  obtain ⟨-, -, -, -, fNA, -⟩ := spr_facts X hG hprA
  have hw16 : 16 ≤ X.w := hG.2.1.1
  have hw15 : (2 : ℤ) ^ 15 ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNAw : (X.cfg.NA X.n : ℤ) < 2 ^ (X.w - 1) := by
    rw [← fNA]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  have hmu : rmu X A = X.cfg.NA X.n + 1 - m := by
    simp only [rmu, if_pos hst, h24, Int.toNat_natCast]
  set A1 := A.setv 26 (A.v 24 - A.v vNA) with hA1
  have h26 : (A1.v 26).toInt = (m : ℤ) - X.cfg.NA X.n := by
    simp only [hA1, St.setv_v, if_true]
    exact vt_sub _ _ _ _ h24 fNA (by omega) (by push_cast; linarith) (by push_cast; linarith)
  have e1 : ∀ y : Fin NV, y ≠ 26 → A1.v y = A.v y := fun y h => sv _ _ _ _ h
  have e1a : A1.a = A.a := rfl
  unfold retBody
  refine Runs.step' (HExec.sub 26 24 vNA A c) ?_ (k2 := YN X + 59) (by omega)
  by_cases hm : m < X.cfg.NA X.n
  · have hneg : (A1.v 26).toInt < 0 := by rw [h26]; omega
    have hYN : YN X = 700 * (X.K * ((X.n + 1) ^ 2 + X.L) + 1) := if_neg (by omega)
    have pf1 : PFr A0 A1 := by
      refine ⟨fun y h1 h2 => ?_, fun u hu => Ca u hu, Ce⟩
      rw [e1 y (by rintro rfl; exact absurd h1 (by decide))]; exact Cv y (by omega) h2
    have hpr1 : X.S_pr A1 := S_pr_frame X hpr pf1
    have hNm : X.cfg.NA X.n - m = (X.cfg.NA X.n - (m + 1)) + 1 := by omega
    refine (Runs.iteT' hneg (Runs.seq' (attHS_runs X hG hn0 j hj A1 c hpr1
      (by rw [e1 21 (by decide), Cv 21 (by decide) (by decide)]; exact h21) CC)
      (fun A2 c2 h2 => ?_) (k2 := 40) le_rfl)).mono (by rw [hYN]; omega) (fun _ _ h => h)
    obtain ⟨hc2, g2, g28, gsl, gok, gv, ga, gS, gR, ge⟩ := h2
    have v2 : ∀ y : Fin NV, y.val < 24 → y ≠ vFAIL → A2.v y = A0.v y := fun y hy hf => by
      rw [gv y (by omega), e1 y (by rintro rfl; exact absurd hy (by decide))]; exact Cv y hy hf
    have a2 : ∀ u : Fin NA, u ≠ aSIG → u ≠ aRHO → u ≠ aCNT → A2.a u = A.a u :=
      fun u h1 h2 h3 => by rw [ga u h1 h2 h3]; rfl
    have hF2 : (A2.v vFAIL).toInt = 0 := by
      rw [gv vFAIL (by decide), e1 vFAIL (by decide)]; exact hF
    rcases gok with ⟨g29, hok⟩ | ⟨g29, hnok⟩
    · have hJ := J_bigI X
      have hW : Win X.w (bigI X.cfg X.n) := hG.2.1.2.2.1.mono (Nat.le_add_right _ _)
      have h21' : (A2.v 21).toInt = j := by
        rw [gv 21 (by decide), e1 21 (by decide), Cv 21 (by decide) (by decide)]; exact h21
      have hn21 : A2.nat 21 = j := by simp [St.nat, h21']
      have hjB : j ≤ bigI X.cfg X.n := by omega
      unfold okBr
      refine (Runs.iteT' (by rw [g29]; norm_num) (Runs.step' (HExec.aset aPJ 21 28 A2 c2
        (by rw [h21']; positivity) (hW.mono (by rw [hn21]; exact hjB)))
        ((Runs.prim (HExec.setc 25 0 _ c2)).mono le_rfl ?_) le_rfl (k := cA aPJ + cC 0))).mono
        (by have := cA_le aPJ; rw [cC_0]; omega) (fun _ _ h => h)
      rintro A4 c4 ⟨rfl, rfl⟩
      rw [hn21]
      set A3 := A2.seta aPJ j (A2.v 28) with hA3
      have a3 : ∀ u : Fin NA, u ≠ aPJ → (A3.setv 25 (BitVec.ofInt X.w 0)).a u = A2.a u := by
        intro u hu; funext l; simp [hA3, hu]
      have v3 : ∀ y : Fin NV, y ≠ 25 → (A3.setv 25 (BitVec.ofInt X.w 0)).v y = A2.v y := by
        intro y hy; rw [sv _ _ _ _ hy]; rfl
      have hmu' : rmu X (A3.setv 25 (BitVec.ofInt X.w 0)) = 0 := by
        simp only [rmu, St.setv_v, if_true]; rw [vt_c hw16 0 (by norm_num) (by norm_num)]; simp
      unfold RInv Cm Slot
      refine ⟨⟨⟨fun y hy hf => by rw [v3 y (by rintro rfl; exact absurd hy (by decide))]; exact v2 y hy hf,
        fun u hu => by rw [a3 u (by rintro rfl; exact absurd hu (by decide)),
          a2 u (by rintro rfl; exact absurd hu (by decide)) (by rintro rfl; exact absurd hu (by decide))
          (by rintro rfl; exact absurd hu (by decide))]; exact Ca u hu,
        by simp only [St.setv_e, hA3, St.seta_e]; rw [ge]; exact Ce,
        fun x hx => by rw [a3 aCNT (by decide)]; exact g2 x hx,
        fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, Or.inr (Or.inl ⟨?_, ?_, ((attemptL X.n X.Rp X.K X.L).run X.ω c).1, ?_, ?_⟩)⟩, ?_⟩
      · simp only [St.setv_a, hA3, St.seta_a, true_and, hl, if_false]
        rw [ga aPJ (by decide) (by decide) (by decide)]; exact CP l hl
      · rw [a3 aSIG (by decide), gS l hl]; exact CS l hl
      · rw [a3 aRHO (by decide), gR l hl]; exact CR l hl
      · simp only [St.setv_v, if_true]; exact vt_c hw16 0 (by norm_num) (by norm_num)
      · rw [v3 vFAIL (by decide)]; exact hF2
      · rw [hR, Rt, hNm, retry_ok _ _ _ _ _ hok, hc2]
      · refine ⟨?_, fun k => ⟨(alo_congr (a3 aSIG (by decide)) _ _).mpr (gsl k).1,
          (alo_congr (a3 aRHO (by decide)) _ _).mpr (gsl k).2⟩⟩
        simp only [St.setv_a, hA3, St.seta_a, and_self, if_true]; exact g28
      · rw [hmu', hmu]; omega
    · unfold nokBr
      refine (Runs.iteF' (by rw [g29]; norm_num) (Runs.step' (HExec.setc 35 1 A2 c2)
        ((Runs.prim (HExec.add 24 24 35 _ c2)).mono le_rfl ?_) le_rfl (k := cC 1 + 1))).mono
        (by have := cC_1; omega) (fun _ _ h => h)
      rintro A4 c4 ⟨rfl, rfl⟩
      set A3 := A2.setv 35 (BitVec.ofInt X.w 1) with hA3
      have v3 : ∀ y : Fin NV, y ≠ 24 → y ≠ 35 → (A3.setv 24 (A3.v 24 + A3.v 35)).v y = A2.v y := by
        intro y h1 h2; rw [sv _ _ _ _ h1, hA3, sv _ _ _ _ h2]
      have h24' : (A2.v 24).toInt = m := by rw [gv 24 (by decide), e1 24 (by decide)]; exact h24
      have h24n : ((A3.setv 24 (A3.v 24 + A3.v 35)).v 24).toInt = ((m + 1 : ℕ) : ℤ) := by
        simp only [St.setv_v, if_true]
        rw [hA3, sv _ _ _ _ (by decide), St.setv_v, if_pos rfl]
        push_cast
        have hm' : (m : ℤ) < X.cfg.NA X.n := by exact_mod_cast hm
        have hm0 : (0 : ℤ) ≤ m := by positivity
        exact vt_add _ _ _ _ h24' (vt_c hw16 1 (by norm_num) (by norm_num)) (by omega)
          (by linarith) (by linarith)
      have h25 : ((A3.setv 24 (A3.v 24 + A3.v 35)).v 25).toInt = -1 := by
        rw [v3 25 (by decide) (by decide), gv 25 (by decide), e1 25 (by decide)]; exact hst1
      unfold RInv Cm
      refine ⟨⟨⟨fun y hy hf => by
          rw [v3 y (by rintro rfl; exact absurd hy (by decide)) (by rintro rfl; exact absurd hy (by decide))]; exact v2 y hy hf,
        fun u hu => by simp only [St.setv_a, hA3]; rw [a2 u (by rintro rfl; exact absurd hu (by decide))
          (by rintro rfl; exact absurd hu (by decide)) (by rintro rfl; exact absurd hu (by decide))]; exact Ca u hu,
        by simp only [St.setv_e, hA3]; rw [ge]; exact Ce,
        fun x hx => by simp only [St.setv_a, hA3]; exact g2 x hx,
        fun l hl => by simp only [St.setv_a, hA3]; rw [a2 aPJ (by decide) (by decide) (by decide)]; exact CP l hl,
        fun l hl => by simp only [St.setv_a, hA3]; rw [gS l hl]; exact CS l hl,
        fun l hl => by simp only [St.setv_a, hA3]; rw [gR l hl]; exact CR l hl⟩,
        Or.inl ⟨h25, by rw [v3 vFAIL (by decide) (by decide)]; exact hF2, m + 1, h24n, by omega, ?_⟩⟩, ?_⟩
      · rw [hR, Rt, Rt, hNm, retry_nok _ _ _ _ _ hnok, hc2]
      · rw [hmu]; simp only [rmu, h25, h24n]; norm_num; omega
  · have hmE : m = X.cfg.NA X.n := by omega
    have hpos : ¬ (A1.v 26).toInt < 0 := by rw [h26]; omega
    unfold failBr
    refine (Runs.iteF' hpos (Runs.step' (HExec.setc vFAIL (-1) A1 c)
      ((Runs.prim (HExec.setc 25 0 _ c)).mono le_rfl ?_) (by rw [cC_m1, cC_0]) (k := 8))).mono
      (by omega) (fun _ _ h => h)
    rintro A3 c3 ⟨rfl, rfl⟩
    set A2 := A1.setv vFAIL (BitVec.ofInt X.w (-1)) with hA2
    have v3 : ∀ y : Fin NV, y ≠ 25 → y ≠ vFAIL → y ≠ 26 → (A2.setv 25 (BitVec.ofInt X.w 0)).v y = A.v y := by
      intro y h1 h2 h3; rw [sv _ _ _ _ h1, hA2, sv _ _ _ _ h2, e1 y h3]
    have h25 : ((A2.setv 25 (BitVec.ofInt X.w 0)).v 25).toInt = 0 := by
      simp only [St.setv_v, if_true]; exact vt_c hw16 0 (by norm_num) (by norm_num)
    unfold RInv Cm
    refine ⟨⟨⟨fun y hy hf => by
        rw [v3 y (by rintro rfl; exact absurd hy (by decide)) hf (by rintro rfl; exact absurd hy (by decide))]; exact Cv y hy hf, fun u hu => Ca u hu, Ce, CC, CP, CS, CR⟩,
      Or.inr (Or.inr ⟨h25, ?_, ?_⟩)⟩, ?_⟩
    · rw [sv _ _ _ _ (by decide), hA2, St.setv_v, if_pos rfl]; exact vt_c hw16 (-1) (by norm_num) (by norm_num)
    · rw [hR, Rt, hmE, Nat.sub_self, retry_zero]
    · rw [hmu]; simp only [rmu, h25]; norm_num; omega

theorem runJ_runs (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (j : ℕ) (hj : j < X.J)
    (A0 : St X.w) (c0 : ℕ) (hpr : X.S_pr A0) (h21 : (A0.v 21).toInt = j)
    (hCNT : ∀ x < X.L * (2 * X.Rp), (A0.a aCNT x).toInt = 0) (hF : (A0.v vFAIL).toInt = 0) :
    Runs X.E runJ A0 c0 (8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5)) (fun A c => Cm X j A0 A ∧
      (((A.v vFAIL).toInt = 0 ∧ ∃ x, Rt X c0 (X.cfg.NA X.n) = (some x, c) ∧ Slot X j A x) ∨
        ((A.v vFAIL).toInt = -1 ∧ Rt X c0 (X.cfg.NA X.n) = (none, c)))) := by
  have hw16 : 16 ≤ X.w := hG.2.1.1
  unfold runJ
  set A1 := A0.setv 24 (BitVec.ofInt X.w 0) with hA1
  set A2 := A1.setv 25 (BitVec.ofInt X.w (-1)) with hA2
  have e2 : ∀ y : Fin NV, y ≠ 24 → y ≠ 25 → A2.v y = A0.v y := fun y h1 h2 => by
    rw [hA2, sv _ _ _ _ h2, hA1, sv _ _ _ _ h1]
  have h25 : (A2.v 25).toInt = -1 := by
    rw [hA2, St.setv_v, if_pos rfl]; exact vt_c hw16 (-1) (by norm_num) (by norm_num)
  have h24 : (A2.v 24).toInt = ((0 : ℕ) : ℤ) := by
    rw [hA2, sv _ _ _ _ (by decide), hA1, St.setv_v, if_pos rfl]
    exact vt_c hw16 0 (by norm_num) (by norm_num)
  have hI : RInv X j A0 c0 A2 c0 := by
    unfold RInv Cm
    refine ⟨⟨fun y hy hf => e2 y (by rintro rfl; exact absurd hy (by decide))
        (by rintro rfl; exact absurd hy (by decide)), fun u hu => rfl, rfl, hCNT,
        fun l hl => rfl, fun l hl => rfl, fun l hl => rfl⟩,
      Or.inl ⟨h25, by rw [e2 vFAIL (by decide) (by decide)]; exact hF, 0, h24, Nat.zero_le _,
        by rw [Nat.sub_zero]⟩⟩
  have hrmu : rmu X A2 = X.cfg.NA X.n + 1 := by
    simp only [rmu, h25, h24]; norm_num
  refine Runs.step' (HExec.setc 24 0 A0 c0) (Runs.step' (HExec.setc 25 (-1) A1 c0)
    ((hloop_while 25 retBody (RInv X j A0 c0) (rmu X) (YN X + 60)
      (fun A c hI hst => retBody_step X hG hn0 j hj A0 c0 hpr h21 A c hI hst) A2 c0 hI).mono
      (by rw [hrmu]) ?_) (by rw [cC_m1]) (k2 := (X.cfg.NA X.n + 1) * (YN X + 65) + 5))
    (by rw [cC_0]; omega) (k2 := 6 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5))
  rintro A c ⟨⟨hC, ⟨h1, -⟩ | ⟨-, h2, x, hx, hs⟩ | ⟨-, h3, h3'⟩⟩, hst⟩
  · rw [h1] at hst; exact absurd (by norm_num) hst
  · exact ⟨hC, Or.inl ⟨h2, x, hx, hs⟩⟩
  · exact ⟨hC, Or.inr ⟨h3, h3'⟩⟩

end X

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg retry seqOpt)

attribute [local simp] iv_toInt

lemma retry_mem {β : Type} (s : Sampler β) (ok : β → Prop) (ω : Coins) : ∀ (m c : ℕ) (x : β) (c' : ℕ),
    (retry s ok m).run ω c = (some x, c') → ∃ c'', x = (s.run ω c'').1
  | 0, c, x, c', h => by rw [retry_zero] at h; cases h
  | m + 1, c, x, c', h => by
    by_cases hk : ok (s.run ω c).1
    · rw [retry_ok _ _ _ _ _ hk] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact ⟨c, h.1.symm⟩
    · rw [retry_nok _ _ _ _ _ hk] at h
      exact retry_mem s ok ω m _ x c' h

lemma att_len (n Rp K L : ℕ) (ω : Coins) (c : ℕ) (k : Fin K) :
    ((((attemptL n Rp K L).run ω c).1.2 k).1).length = n ∧
      ((((attemptL n Rp K L).run ω c).1.2 k).2).length = L := by
  rw [attemptL_run]
  obtain ⟨-, hv1⟩ := vecS_run (partL n L) ω dP K (c + 1)
  simp only
  rw [hv1 k]
  obtain ⟨c', hc'⟩ := vrun_mem (partL n L) ω dP K (c + 1) k k.2
  rw [hc']
  obtain ⟨h1, h2⟩ := partL_perm n L ω c'
  exact ⟨by rw [h1.length_eq, idxL_length], by rw [h2.length_eq, idxL_length]⟩

lemma blk_lt {j j' K k n i : ℕ} (hj : j' < j) (hk : k < K) (hi : i < n) :
    (j' * K + k) * n + i < (j * K) * n := by
  have h1 : (j' * K + k) * n + i < (j' * K + k + 1) * n := by nlinarith
  have h2 : j' * K + k + 1 ≤ j * K := by
    have : (j' + 1) * K ≤ j * K := Nat.mul_le_mul_right _ hj
    nlinarith
  exact h1.trans_le (Nat.mul_le_mul_right _ h2)

def zeroHS : HS := forLoop 17 16 18 19 (.seq (.setc 20 0) (.aset aCNT 17 20))

theorem zero_runs {w : ℕ} {E : Env} (hw : 16 ≤ w) (A : St w) (c M : ℕ) (hM : (A.v 16).toInt = M)
    (hW : Win w M) :
    Runs E zeroHS A c (M * 39 + 12) (fun A' c' => c' = c ∧ (∀ x < M, (A'.a aCNT x).toInt = 0) ∧
      (∀ y : Fin NV, y.val < 16 → A'.v y = A.v y) ∧ (∀ u, u ≠ aCNT → A'.a u = A.a u) ∧
      A'.e = A.e) := by
  have hMw : (M : ℤ) < 2 ^ (w - 1) := by rw [← hM]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  let Inv : ℕ → St w → ℕ → Prop := fun k A' c' => c' = c ∧ (∀ x < k, (A'.a aCNT x).toInt = 0) ∧
      (∀ y : Fin NV, y.val < 17 → A'.v y = A.v y) ∧ (∀ u, u ≠ aCNT → A'.a u = A.a u) ∧ A'.e = A.e
  have H := forLoop_runs (E := E) 17 16 18 19 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.setc 20 0) (.aset aCNT 17 20)) M 32 hMw Inv ?_ ?_ A c
    ⟨rfl, fun x hx => absurd hx (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩ hM
  · refine H.mono (by omega) ?_
    rintro A' c' ⟨⟨h1, h2, h3, h4, h5⟩, -⟩
    exact ⟨h1, h2, fun y hy => h3 y (by omega), h4, h5⟩
  · rintro k A' c' x u hx ⟨h1, h2, h3, h4, h5⟩
    have hx17 : 17 ≤ x.val := by rcases hx with rfl | rfl | rfl <;> decide
    exact ⟨h1, h2, fun y hy => by rw [St.setv_v, if_neg (by rintro rfl; omega)]; exact h3 y hy, h4, h5⟩
  · intro k hk A1 c1 ⟨h1, h2, h3, h4, h5⟩ hi hone hn
    set A2 := A1.setv 20 (BitVec.ofInt w 0) with hA2
    have hi2 : (A2.v 17).toInt = k := by rw [hA2, sv _ _ _ _ (by decide)]; exact hi
    have hn2 : A2.nat 17 = k := by simp [St.nat, hi2]
    refine Runs.step' (HExec.setc 20 0 A1 c1) ((Runs.prim (HExec.aset aCNT 17 20 A2 c1
      (by rw [hi2]; positivity) (hW.mono (by rw [hn2]; omega)))).mono le_rfl ?_)
      (by have := cA_le aCNT; rw [cC_0]; omega)
    rintro A3 c3 ⟨rfl, rfl⟩
    rw [hn2]
    have ev : ∀ y : Fin NV, y ≠ 20 → (A2.seta aCNT k (A2.v 20)).v y = A1.v y := fun y hy => by
      rw [St.seta_v, hA2, sv _ _ _ _ hy]
    refine ⟨⟨h1, fun x hx => ?_, fun y hy => ?_, fun u hu => ?_, ?_⟩, ev 17 (by decide),
      ev 16 (by decide), ev 19 (by decide)⟩
    · rw [St.seta_a]
      by_cases hxk : x = k
      · rw [if_pos ⟨rfl, hxk⟩, hA2, St.setv_v, if_pos rfl]; exact vt_c hw 0 (by norm_num) (by norm_num)
      · rw [if_neg (fun h => hxk h.2)]; exact h2 x (by omega)
    · rw [ev y (by rintro rfl; exact absurd hy (by decide))]; exact h3 y hy
    · funext l; rw [St.seta_a, if_neg (fun h => hu h.1)]; exact congrFun (h4 u hu) l
    · rw [St.seta_e]; exact h5

def jBody : HS := .ite vFAIL .skip runJ
def preHS : HS := seqs [.setc vFAIL 0, .mul 16 vL vRP, .add 16 16 16]
def mainHS : HS := .seq preHS (.seq zeroHS (forLoop 21 vJ 22 23 jBody))

def efB : HS → Bool
  | .orc _ _ => false
  | .seq a b => efB a && efB b
  | .ite _ a b => efB a && efB b
  | .loop _ b => efB b
  | _ => true

lemma efB_sound : ∀ s, efB s = true → s.EvalFree
  | .skip, _ => trivial
  | .setc _ _, _ => trivial
  | .mov _ _, _ => trivial
  | .add _ _ _, _ => trivial
  | .sub _ _ _, _ => trivial
  | .mul _ _ _, _ => trivial
  | .udiv _ _ _, _ => trivial
  | .umod _ _ _, _ => trivial
  | .aget _ _ _, _ => trivial
  | .aset _ _ _, _ => trivial
  | .eget _ _, _ => trivial
  | .eset _ _, _ => trivial
  | .coin _ _, _ => trivial
  | .orc _ _, h => by simp [efB] at h
  | .seq a b, h => by
    simp only [efB, Bool.and_eq_true] at h; exact ⟨efB_sound a h.1, efB_sound b h.2⟩
  | .ite _ a b, h => by
    simp only [efB, Bool.and_eq_true] at h; exact ⟨efB_sound a h.1, efB_sound b h.2⟩
  | .loop _ b, h => by simp only [efB] at h; exact efB_sound b h

lemma mainHS_ef : mainHS.EvalFree := efB_sound _ (by decide)

section X
variable (X : PCtx)

noncomputable def sR : Sampler (Option (AttL X.K)) :=
  retry (attemptL X.n X.Rp X.K X.L) X.okL (X.cfg.NA X.n)

def d0 (K : ℕ) : AttL K := (0, fun _ => dP)

def SlotL (j : ℕ) (A : St X.w) (x : AttL X.K) : Prop :=
  Slot X j A x ∧ ∀ k : Fin X.K, (x.2 k).1.length = X.n ∧ (x.2 k).2.length = X.L

def OInv (A0 : St X.w) (c1 : ℕ) (j : ℕ) (A : St X.w) (c : ℕ) : Prop :=
  PFr A0 A ∧ (∀ x < X.L * (2 * X.Rp), (A.a aCNT x).toInt = 0) ∧
  (((A.v vFAIL).toInt = 0 ∧ ∃ acc : List (AttL X.K), acc.length = j ∧
      (∀ j' < j, SlotL X j' A (acc.getD j' (d0 X.K))) ∧
      goL (sR X) X.ω X.J [] c1 = goL (sR X) X.ω (X.J - j) acc c) ∨
   ((A.v vFAIL).toInt = -1 ∧ goL (sR X) X.ω X.J [] c1 = (none, c)))

lemma slot_pres {j j' : ℕ} (hj : j' < j) {A A0 : St X.w} {x : AttL X.K}
    (hC : Cm X j A0 A) (hs : SlotL X j' A0 x) : SlotL X j' A x := by
  obtain ⟨-, -, -, -, CP, CS, CR⟩ := hC
  obtain ⟨⟨hs1, hs2⟩, hl⟩ := hs
  refine ⟨⟨by rw [CP j' (by omega)]; exact hs1, fun k => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩, hl⟩
  · have hi' : i < X.n := by rw [← (hl k).1]; exact hi
    rw [CS _ (Or.inl (blk_lt hj k.2 hi'))]; exact (hs2 k).1 i hi
  · have hi' : i < X.L := by rw [← (hl k).2]; exact hi
    rw [CR _ (Or.inl (blk_lt hj k.2 hi'))]; exact (hs2 k).2 i hi

theorem jBody_step (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (A0 : St X.w) (c1 : ℕ)
    (hpr : X.S_pr A0) (j : ℕ) (hj : j < X.J) (A : St X.w) (c : ℕ) (hI : OInv X A0 c1 j A c)
    (h21 : (A.v 21).toInt = j) :
    Runs X.E jBody A c (8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) (fun A' c' =>
      OInv X A0 c1 (j + 1) A' c' ∧ A'.v 21 = A.v 21 ∧ A'.v vJ = A.v vJ ∧ A'.v 23 = A.v 23) := by
  obtain ⟨hP, hC, ⟨hF, acc, hlen, hS, hG'⟩ | ⟨hF, hG'⟩⟩ := hI
  · unfold jBody
    refine Runs.iteF' (by rw [hF]; norm_num) ((runJ_runs X hG hn0 j hj A c (S_pr_frame X hpr hP)
      h21 hC hF).mono le_rfl ?_)
    rintro A' c' ⟨hCm, ⟨hF', x, hx, hsl⟩ | ⟨hF', hx⟩⟩
    all_goals
      have pf : PFr A0 A' := PFr.trans hP ⟨fun y h1 h2 => hCm.1 y (by omega) h2, hCm.2.1, hCm.2.2.1⟩
      have hJj : X.J - j = (X.J - (j + 1)) + 1 := by omega
      refine ⟨⟨pf, hCm.2.2.2.1, ?_⟩, hCm.1 21 (by decide) (by decide),
        hCm.1 vJ (by decide) (by decide), hCm.1 23 (by decide) (by decide)⟩
    · have hx' : (sR X).run X.ω c = (some x, c') := hx
      obtain ⟨c'', hc''⟩ := retry_mem _ _ _ _ _ _ _ hx'
      refine Or.inl ⟨hF', acc ++ [x], by simp [hlen], fun j' hj' => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact slot_pres X hlt hCm (hS j' hlt)
        · rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
          refine ⟨hsl, fun k => ?_⟩
          simp only [List.getD_cons_zero]
          rw [hc'']; exact att_len _ _ _ _ _ _ k
      · rw [hG', hJj, goL_succ_some _ _ _ _ _ x (by rw [hx']), hx']
    · have hx' : (sR X).run X.ω c = (none, c') := hx
      refine Or.inr ⟨hF', ?_⟩
      rw [hG', hJj, goL_succ_none _ _ _ _ _ (by rw [hx']), hx']
  · unfold jBody
    refine (Runs.iteT' (by rw [hF]; norm_num) (Runs.done ?_)).mono (by omega) (fun _ _ h => h)
    exact ⟨⟨hP, hC, Or.inr ⟨hF, hG'⟩⟩, rfl, rfl, rfl⟩

end X

end RS3_PR6

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace RS3_PR6

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps labelOf vecS primesIn theta lg retry seqOpt rootP)

attribute [local simp] iv_toInt

lemma lg_le_Rp (cfg : VCfg) (n : ℕ) (hn : 1 ≤ n) : lg n ≤ cfg.Rp n := by
  unfold RecoveryStorage3SUM.Variant.Cfg.Rp
  have h1 : 1 ≤ rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) := rootP_pos hn
  calc lg n ≤ lg n ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) * lg n ^ 3 := Nat.le_mul_of_pos_left _ h1

lemma preHS_safe : Safe preHS := by decide
lemma preHS_wv : ∀ y : Fin NV, y ≠ vFAIL → y ≠ 16 → wvS preHS y = false := by decide
lemma preHS_cost : zcost preHS = 4 := by simp [preHS, seqs, zcost, cC_0]

section X
variable (X : PCtx)

theorem main_runs (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (A : St X.w) (hpr : X.S_pr A)
    (hext : X.ExtInit A) :
    Runs X.E mainHS A X.c1 (4 + ((X.L * (2 * X.Rp)) * 39 + 12 +
      (X.J * ((8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) + 7) + 12)))
      (fun A' c' => X.S_att A' ∧ X.ExtInit A' ∧ c' = X.c2) := by
  have hn : 1 ≤ X.n := by omega
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bigI_facts X.cfg X.n hn hG.2.2.1 hG.2.2.2.1
  have hW : Win X.w (bigI X.cfg X.n) := hG.2.1.2.2.1.mono (Nat.le_add_right _ _)
  have hw16 : 16 ≤ X.w := hG.2.1.1
  have hWb := Win_lt hW
  obtain ⟨⟨⟨⟨_, _, _, fL, _, fRP, _, fJ, _⟩, _⟩, _⟩, _⟩ := id hpr
  simp only [VI] at fL fRP fJ
  have hz : zok X.w preHS (toZ A) := by simp [preHS, seqs, zok]
  refine Runs.seq' (Runs.frame (zrun (E := X.E) preHS A hz X.c1)) (fun A1 c1 h1 => ?_)
    (k2 := (X.L * (2 * X.Rp)) * 39 + 12 +
      (X.J * ((8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) + 7) + 12)) (by rw [preHS_cost])
  obtain ⟨⟨hA1, rfl⟩, hfr1⟩ := h1
  have pf1 : PFr A A1 := Fr.pfr preHS_safe hfr1
  have hM : ((X.L * (2 * X.Rp) : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    have : ((X.L * (2 * X.Rp) : ℕ) : ℤ) ≤ bigI X.cfg X.n := by exact_mod_cast b1
    linarith
  have h16 : (A1.v 16).toInt = ((X.L * (2 * X.Rp) : ℕ) : ℤ) := by
    rw [hA1, emb_v]
    have e : (zsl preHS (toZ A)).v 16 = ((X.L * (2 * X.Rp) : ℕ) : ℤ) := by
      simp only [preHS, seqs, zsl, ZS.setv_v, toZ_v, Fin.isValue]
      simp only [vFAIL, vL, vRP] at fL fRP ⊢
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, fL, fRP]
      push_cast; ring
    rw [e]; exact toInt_iv_nat (by positivity) hM
  have hF1 : (A1.v vFAIL).toInt = 0 := by
    rw [hA1, emb_v]
    have e : (zsl preHS (toZ A)).v vFAIL = 0 := by
      simp only [preHS, seqs, zsl, ZS.setv_v, toZ_v]
      simp only [vFAIL, vL, vRP, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [e]; exact vt_c hw16 0 (by norm_num) (by norm_num)
  have hJ1 : (A1.v vJ).toInt = X.J := by
    rw [hfr1.1 vJ (preHS_wv vJ (by decide) (by decide))]; exact fJ
  refine Runs.seq' (zero_runs (E := X.E) hw16 A1 X.c1 _ h16 (hW.mono b1)) (fun A2 c2 h2 => ?_)
    (k2 := X.J * ((8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) + 7) + 12) le_rfl
  obtain ⟨rfl, hC2, hv2, ha2, he2⟩ := h2
  have pf2 : PFr A A2 := PFr.trans pf1 ⟨fun y h1 h2 => hv2 y h1,
    fun u hu => ha2 u (by rintro rfl; exact absurd hu (by decide)), he2⟩
  have hpr2 : X.S_pr A2 := S_pr_frame X hpr pf2
  have hF2 : (A2.v vFAIL).toInt = 0 := by rw [hv2 vFAIL (by decide)]; exact hF1
  have hJ2 : (A2.v vJ).toInt = X.J := by rw [hv2 vJ (by decide)]; exact hJ1
  have hJw : (X.J : ℤ) < 2 ^ (X.w - 1) := by
    rw [← hJ2]; exact (BitVec.toInt_lt).trans_le (le_refl _)
  have H := forLoop_runs (E := X.E) 21 vJ 22 23 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) jBody X.J (8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) hJw
    (OInv X A2 X.c1) ?_ (fun k hk B d hI hi hone hn => jBody_step X hG hn0 A2 X.c1 hpr2 k hk B d hI hi)
    A2 X.c1 ⟨PFr.refl _, hC2, Or.inl ⟨hF2, [], rfl, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      by rw [Nat.sub_zero]⟩⟩ hJ2
  · refine H.mono le_rfl ?_
    rintro A' c' ⟨⟨hP', hC', hcase⟩, -⟩
    have pf : PFr A A' := PFr.trans pf2 hP'
    have e := seqOpt_goL (sR X) X.ω X.J [] X.c1
    have hatt : X.att = (seqOpt X.J (sR X)).run X.ω X.c1 := rfl
    rw [← hatt] at e
    have hc2 : X.c2 = X.att.2 := rfl
    rcases hcase with ⟨hF', acc, hlen, hS', hG'⟩ | ⟨hF', hG'⟩
    · rw [hG', Nat.sub_self] at e
      have e0 : goL (sR X) X.ω 0 acc c' = (some acc, c') := rfl
      rw [e0] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rcases hA : X.att.1 with _ | f
      · rw [hA] at e1; simp at e1
      · rw [hA] at e1
        simp only [Option.map_some, Option.some.injEq, List.nil_append] at e1
        refine ⟨⟨S_pr_frame X hpr pf, ?_, ?_⟩, ExtInit_frame X hext pf, by rw [hc2, e2]⟩
        · unfold VI; rw [hA]; simpa using hF'
        · intro runsL hr
          rw [hA] at hr
          cases hr
          intro j
          have := (hS' j j.2).1
          rw [e1, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at this
          exact this
    · rw [hG'] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rcases hA : X.att.1 with _ | f
      · refine ⟨⟨S_pr_frame X hpr pf, ?_, ?_⟩, ExtInit_frame X hext pf, by rw [hc2, e2]⟩
        · unfold VI; rw [hA]; simpa using hF'
        · intro runsL hr; rw [hA] at hr; cases hr
      · rw [hA] at e1; simp at e1
  · rintro k B d x u hx ⟨hP, hC, hcase⟩
    have hx21 : 21 ≤ x.val := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨⟨fun y h1 h2 => by rw [sv _ _ _ _ (by rintro rfl; omega)]; exact hP.1 y h1 h2,
      hP.2.1, hP.2.2⟩, hC, ?_⟩
    rcases hcase with ⟨hF, acc, hlen, hS, hG'⟩ | ⟨hF, hG'⟩
    · exact Or.inl ⟨by rw [sv _ _ _ _ (by rintro rfl; exact absurd hx21 (by decide))]; exact hF,
        acc, hlen, fun j' hj' => hS j' hj', hG'⟩
    · exact Or.inr ⟨by rw [sv _ _ _ _ (by rintro rfl; exact absurd hx21 (by decide))]; exact hF, hG'⟩

lemma tot_le (hn0 : X.cfg.n0 < X.n) :
    4 + ((X.L * (2 * X.Rp)) * 39 + 12 +
      (X.J * ((8 + ((X.cfg.NA X.n + 1) * (YN X + 65) + 5) + 5) + 7) + 12)) ≤
      (1700 + 90 * X.cfg.cJ) * X.shAtt := by
  have hn : 1 ≤ X.n := by omega
  unfold PCtx.shAtt
  set Q := X.K * ((X.n + 1) ^ 2 + X.L) + 1 with hQ
  set NA := X.cfg.NA X.n with hNA
  set M := X.L * (2 * X.Rp) with hM
  have hQ1 : 1 ≤ Q := by omega
  have hY : (NA + 1) * (YN X + 65) ≤ 1530 * (NA * Q) + 65 := by
    unfold YN
    rw [← hNA, ← hQ]
    split_ifs with h
    · rw [h]; norm_num
    · have h1 : 1 ≤ NA := by omega
      nlinarith
  have hL1 : 1 ≤ X.L := X.cfg.L_pos X.n
  have hJ : X.J ≤ X.cfg.cJ * M := by
    show X.cfg.cJ * lg X.n ≤ X.cfg.cJ * M
    refine Nat.mul_le_mul_left _ ((lg_le_Rp X.cfg X.n hn).trans ?_)
    show X.Rp ≤ X.L * (2 * X.Rp)
    nlinarith
  have h1 : X.J * ((8 + ((NA + 1) * (YN X + 65) + 5) + 5) + 7) ≤ 1530 * (X.J * NA * Q) + 90 * X.J := by
    have := Nat.mul_le_mul_left X.J (show (8 + ((NA + 1) * (YN X + 65) + 5) + 5) + 7 ≤
      1530 * (NA * Q) + 90 by omega)
    calc _ ≤ X.J * (1530 * (NA * Q) + 90) := this
      _ = _ := by ring
  have h2 : 90 * X.J ≤ 90 * (X.cfg.cJ * M) := Nat.mul_le_mul_left _ hJ
  have h3 : (1700 + 90 * X.cfg.cJ) * (X.J * NA * Q + M + 1) =
      1700 * (X.J * NA * Q) + 1700 * M + 1700 + 90 * X.cfg.cJ * (X.J * NA * Q) +
        90 * (X.cfg.cJ * M) + 90 * X.cfg.cJ := by ring
  rw [h3]
  have h4 : 0 ≤ 90 * X.cfg.cJ * (X.J * NA * Q) := Nat.zero_le _
  omega

end X

end RS3_PR6

open RS3_PR6 in
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RS3_RR
  RecoveryStorage3SUM.Sampler RecoveryStorage3SUM.PR in
theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w), X.S_pr A → X.ExtInit A →
    Runs X.E ph A X.c1 (κ * X.shAtt) (fun A' c' => X.S_att A' ∧ X.ExtInit A' ∧ c' = X.c2) := by
  refine ⟨mainHS, mainHS_ef, 1700 + 90 * S.cfg.cJ, fun X hS hG hn0 A hpr hext => ?_⟩
  have hc : X.cfg.cJ = S.cfg.cJ := by show X.S.cfg.cJ = S.cfg.cJ; rw [hS]
  rw [← hc]
  exact (main_runs X hG hn0 A hpr hext).mono (tot_le X hn0) (fun _ _ h => h)
