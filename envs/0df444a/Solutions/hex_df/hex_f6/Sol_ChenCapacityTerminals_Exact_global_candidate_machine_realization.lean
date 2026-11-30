-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.global_candidate_machine_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:45:58.974031+00:00
-- url     : https://prove2.me/submissions/ad89ed9f-b3ef-40b3-a501-13093b4ad7a4

import Definitions.hex_a8.hex_aa.Def_CCT_HLCore
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_7b.hex_54.Def_ChenCapacityTerminals_Exact_CandidateReduction

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

abbrev NV : ℕ := 64
abbrev NA : ℕ := 32

def hcfg : Cfg := ⟨-1, -2, by decide⟩

def TONE : ℤ := -3
def TA : ℤ := -4
def TB : ℤ := -5
def TN : ℤ := -6

def vaddr (x : Fin NV) : ℤ := -(16 + (x : ℤ))
def aaddr (t : Fin NA) (k : ℕ) : ℤ := -(100 + 32 * (k : ℤ) + (t : ℤ))

def Tmp (a : ℤ) : Prop := -15 ≤ a ∧ a ≤ -1

theorem upd_eq {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) (x : ℤ) :
    upd m a v x = if x = a then v else m x := rfl

@[simp] theorem upd_same {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) : upd m a v a = v := by
  simp [upd_eq]

theorem upd_ne {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) (x : ℤ) (h : x ≠ a) :
    upd m a v x = m x := by simp [upd_eq, h]

theorem upd_upd {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v w : BitVec W) :
    upd (upd m a v) a w = upd m a w := by
  funext x; simp only [upd_eq]; split_ifs <;> rfl

def bnatF (dst : ℤ) : ℕ → ℕ → Stmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

def bnat (dst : ℤ) (n : ℕ) : Stmt := bnatF dst n n

theorem bnatF_fuel (dst : ℤ) : ∀ f g n : ℕ, n ≤ f → n ≤ g → bnatF dst f n = bnatF dst g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this; cases g <;> simp [bnatF]
  | succ f ih =>
    intro g n hf hg
    by_cases hn : n = 0
    · subst hn; cases g <;> simp [bnatF]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bnatF, if_neg hn]
      rw [ih g' (n / 2) (by omega) (by omega)]

theorem bnat_zero (dst : ℤ) : bnat dst 0 = .op (.sub dst dst dst) := rfl

theorem bnat_succ (dst : ℤ) (k : ℕ) : bnat dst (k + 1) =
    if (k + 1) % 2 = 0 then .seq (bnat dst ((k + 1) / 2)) (.op (.add dst dst dst))
    else .seq (bnat dst ((k + 1) / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE))) := by
  unfold bnat
  rw [bnatF, if_neg (Nat.succ_ne_zero k), bnatF_fuel dst k ((k + 1) / 2) ((k + 1) / 2) (by omega) le_rfl]

theorem bnat_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (dst : ℤ) (hd : dst ≠ TONE) (n : ℕ) :
    ∀ m : ℤ → BitVec W, m TONE = 1 →
      Exec hcfg O (bnat dst n) m (bnat dst n).size [] (upd m dst (BitVec.ofNat W n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hone
    match n with
    | 0 =>
      rw [bnat_zero]
      have := Exec.op (cfg := hcfg) (O := O) (.sub dst dst dst) m
      simp only [Op.eval, BitVec.sub_self] at this
      simpa [Stmt.size] using this
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have E := ih _ hlt m hone
      by_cases hev : (k + 1) % 2 = 0
      · rw [bnat_succ, if_pos hev]
        have E2 := Exec.op (cfg := hcfg) (O := O) (.add dst dst dst) (upd m dst (BitVec.ofNat W ((k + 1) / 2)))
        have E3 := Exec.seq _ _ _ _ _ _ _ _ _ E E2
        simp only [Op.eval, upd_upd, List.append_nil] at E3
        have hv : (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) = BitVec.ofNat W (k + 1) := by
          rw [upd_same, ← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E3
        simpa [Stmt.size] using E3
      · rw [bnat_succ, if_neg hev]
        have E2 := Exec.op (cfg := hcfg) (O := O) (.add dst dst dst) (upd m dst (BitVec.ofNat W ((k + 1) / 2)))
        simp only [Op.eval, upd_upd] at E2
        have E3 := Exec.op (cfg := hcfg) (O := O) (.add dst dst TONE)
          (upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst))
        simp only [Op.eval, upd_upd] at E3
        have E4 := Exec.seq _ _ _ _ _ _ _ _ _ E (Exec.seq _ _ _ _ _ _ _ _ _ E2 E3)
        simp only [List.append_nil] at E4
        have hv : (upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) dst +
            upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) TONE) = BitVec.ofNat W (k + 1) := by
          simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hd), hone]
          rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl]
          simp only [← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E4
        simpa [Stmt.size, Nat.add_assoc] using E4

def bconst (dst : ℤ) (c : ℤ) : Stmt :=
  if 0 ≤ c then .seq (.op (.one TONE)) (bnat dst c.toNat)
  else .seq (.op (.one TONE)) (.seq (bnat dst (-c).toNat)
    (.seq (.op (.sub TN TN TN)) (.op (.sub dst TN dst))))

theorem bconst_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (dst : ℤ) (hd : dst ≠ TONE)
    (hdn : dst ≠ TN) (c : ℤ) (m : ℤ → BitVec W) :
    ∃ m', Exec hcfg O (bconst dst c) m (bconst dst c).size [] m' ∧ m' dst = BitVec.ofInt W c ∧
      ∀ x, x ≠ dst → x ≠ TONE → x ≠ TN → m' x = m x := by
  have E1 := Exec.op (cfg := hcfg) (O := O) (.one TONE) m
  have h1 : (Op.one TONE).eval m TONE = 1 := by simp [Op.eval, upd_eq]
  by_cases hc : 0 ≤ c
  · simp only [bconst, if_pos hc]
    have E2 := bnat_exec O dst hd c.toNat _ h1
    refine ⟨_, by simpa [Stmt.size] using Exec.seq _ _ _ _ _ _ _ _ _ E1 E2, ?_, ?_⟩
    · rw [upd_same, ← BitVec.ofInt_natCast]; congr 1; omega
    · intro x h1 h2 _; simp [upd_eq, Op.eval, h1, h2]
  · simp only [bconst, if_neg hc]
    have E2 := bnat_exec O dst hd (-c).toNat _ h1
    set m2 := upd ((Op.one TONE).eval m) dst (BitVec.ofNat W (-c).toNat)
    have E3 := Exec.op (cfg := hcfg) (O := O) (.sub TN TN TN) m2
    have E4 := Exec.op (cfg := hcfg) (O := O) (.sub dst TN dst) ((Op.sub TN TN TN).eval m2)
    have E5 := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ E2
      (Exec.seq _ _ _ _ _ _ _ _ _ E3 E4))
    refine ⟨_, by simpa [Stmt.size] using E5, ?_, ?_⟩
    · simp only [Op.eval, upd_same, upd_ne _ _ _ _ hdn, BitVec.sub_self, BitVec.zero_sub, m2]
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]; congr 1; omega
    · intro x h1 h2 h3
      simp [Op.eval, upd_eq, h1, h2, h3, m2]

structure St (W : ℕ) where
  v : Fin NV → BitVec W
  a : Fin NA → ℕ → BitVec W
  e : ℕ → BitVec W

def St.setv {W : ℕ} (A : St W) (x : Fin NV) (w : BitVec W) : St W :=
  ⟨Function.update A.v x w, A.a, A.e⟩
def St.seta {W : ℕ} (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : St W :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k w), A.e⟩
def St.sete {W : ℕ} (A : St W) (n : ℕ) (w : BitVec W) : St W :=
  ⟨A.v, A.a, Function.update A.e n w⟩

def St.nat {W : ℕ} (A : St W) (x : Fin NV) : ℕ := (A.v x).toInt.toNat

def Rep {W : ℕ} (m : ℤ → BitVec W) (A : St W) : Prop :=
  (∀ x, m (vaddr x) = A.v x) ∧ (∀ t k, m (aaddr t k) = A.a t k) ∧ (∀ n : ℕ, m n = A.e n)

theorem vaddr_ne_aaddr (x : Fin NV) (t : Fin NA) (k : ℕ) : vaddr x ≠ aaddr t k := by
  unfold vaddr aaddr; have : (x : ℕ) < 64 := x.isLt; omega
theorem vaddr_ne_nat (x : Fin NV) (n : ℕ) : vaddr x ≠ (n : ℤ) := by unfold vaddr; omega
theorem aaddr_ne_nat (t : Fin NA) (k n : ℕ) : aaddr t k ≠ (n : ℤ) := by unfold aaddr; omega
theorem vaddr_inj {x y : Fin NV} (h : vaddr x = vaddr y) : x = y := by
  unfold vaddr at h; ext; omega
theorem aaddr_inj {t s : Fin NA} {k l : ℕ} (h : aaddr t k = aaddr s l) : t = s ∧ k = l := by
  unfold aaddr at h; have : (t : ℕ) < 32 := t.isLt; have : (s : ℕ) < 32 := s.isLt
  constructor
  · ext; omega
  · omega
theorem tmp_ne_vaddr {a : ℤ} (h : Tmp a) (x : Fin NV) : a ≠ vaddr x := by
  unfold Tmp at h; unfold vaddr; omega
theorem tmp_ne_aaddr {a : ℤ} (h : Tmp a) (t : Fin NA) (k : ℕ) : a ≠ aaddr t k := by
  unfold Tmp at h; unfold aaddr; omega
theorem tmp_ne_nat {a : ℤ} (h : Tmp a) (n : ℕ) : a ≠ (n : ℤ) := by unfold Tmp at h; omega

theorem Rep.of_eq {W : ℕ} {m m' : ℤ → BitVec W} {A : St W} (h : Rep m A)
    (hm : ∀ x, ¬ Tmp x → m' x = m x) : Rep m' A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · rw [hm _ (fun h => tmp_ne_vaddr h x rfl), h1]
  · rw [hm _ (fun h => tmp_ne_aaddr h t k rfl), h2]
  · rw [hm _ (fun h => tmp_ne_nat h n rfl), h3]

theorem Rep.tmp {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) {a : ℤ} (ha : Tmp a)
    (w : BitVec W) : Rep (upd m a w) A :=
  h.of_eq (fun x hx => by simp only [upd_eq]; rw [if_neg]; rintro rfl; exact hx ha)

theorem Rep.jump {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) : Rep (HL.setJ hcfg m) A := by
  unfold HL.setJ
  simp only [Op.eval]
  exact ((h.tmp (by unfold Tmp hcfg; decide) _).tmp (by unfold Tmp hcfg; decide) _).tmp
    (by unfold Tmp hcfg; decide) _

theorem Rep.setv {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (x : Fin NV) (w : BitVec W) :
    Rep (upd m (vaddr x) w) (A.setv x w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.setv, Function.update_apply]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (vaddr_inj e)), if_neg hy, h1]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_aaddr x t k e.symm), h2]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_nat x n e.symm), h3]

theorem Rep.seta {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (t : Fin NA) (k : ℕ)
    (w : BitVec W) : Rep (upd m (aaddr t k) w) (A.seta t k w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.seta]; rw [if_neg (vaddr_ne_aaddr y t k), h1]
  · simp only [upd_eq, St.seta, Function.update_apply]
    by_cases hs : s = t
    · subst hs
      by_cases hl : l = k
      · subst hl; simp
      · rw [if_neg (fun e => hl (aaddr_inj e).2), h2]; simp [hl]
    · rw [if_neg (fun e => hs (aaddr_inj e).1), if_neg hs, h2]
  · simp only [upd_eq, St.seta]; rw [if_neg (fun e => aaddr_ne_nat t k n e.symm), h3]

theorem Rep.sete {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (n : ℕ)
    (w : BitVec W) : Rep (upd m (n : ℤ) w) (A.sete n w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · simp only [upd_eq, St.sete]; rw [if_neg (vaddr_ne_nat y n), h1]
  · simp only [upd_eq, St.sete]; rw [if_neg (aaddr_ne_nat s l n), h2]
  · simp only [upd_eq, St.sete, Function.update_apply]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h3]

def readE {W : ℕ} (e : ℕ → BitVec W) (base : ℕ) : IntegerQuery :=
  let n := (e base).toNat
  let count := (e (base + 1)).toNat
  ⟨⟨n, (List.range count).map fun i =>
    ⟨(e (base + 4 + 3 * i)).toNat, (e (base + 5 + 3 * i)).toNat,
      (e (base + 6 + 3 * i)).toNat⟩⟩,
    (e (base + 2)).toNat, (e (base + 3)).toNat⟩

def writeE {W : ℕ} (e : ℕ → BitVec W) (base : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) :
    ℕ → BitVec W :=
  fun a => if base ≤ a ∧ a < base + Q.graph.arcs.length then
      BitVec.ofNat W (Ans.flow.getD (a - base) 0)
    else if base + Q.graph.arcs.length ≤ a ∧ a < base + Q.graph.arcs.length + Q.graph.n then
      BitVec.ofNat W (if a - base - Q.graph.arcs.length ∈ Ans.shore then 1 else 0)
    else e a

theorem readQuery_rep {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (q : Fin NV)
    (hq : 0 ≤ (A.v q).toInt) : readQuery m (vaddr q) = readE A.e (A.nat q) := by
  obtain ⟨h1, -, h3⟩ := h
  have hb : (m (vaddr q)).toInt = ((A.nat q : ℕ) : ℤ) := by
    rw [h1]; unfold St.nat; omega
  unfold readQuery readE
  simp only [hb]
  have e1 : ∀ j : ℕ, m ((A.nat q : ℤ) + j) = A.e (A.nat q + j) := fun j => by
    rw [← h3]; push_cast; rfl
  have e0 : m (A.nat q : ℤ) = A.e (A.nat q) := h3 _
  have k1 := e1 1; have k2 := e1 2; have k3 := e1 3
  have e4 : ∀ i : ℕ, m ((A.nat q : ℤ) + 4 + 3 * i) = A.e (A.nat q + 4 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e5 : ∀ i : ℕ, m ((A.nat q : ℤ) + 5 + 3 * i) = A.e (A.nat q + 5 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e6 : ∀ i : ℕ, m ((A.nat q : ℤ) + 6 + 3 * i) = A.e (A.nat q + 6 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have hk1 : m ((A.nat q : ℤ) + 1) = A.e (A.nat q + 1) := by rw [← h3]; push_cast; rfl
  simp only [Nat.cast_ofNat] at k2 k3
  have hl : ∀ c : ℕ, (do let a ← List.range c; pure (a:ℤ) : List ℤ) =
      (List.range c).map (fun a : ℕ => (a:ℤ)) := by
    intro c; simp only [List.pure_def, List.bind_eq_flatMap]
    induction (List.range c) <;> simp_all
  simp only [hl, List.map_map, Function.comp_def, e0, hk1, k2, k3, e4, e5, e6]

theorem Rep.write {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (b : ℕ)
    (Q : IntegerQuery) (Ans : IntegerAnswer) :
    Rep (writeAnswer m (b : ℤ) Q Ans) ⟨A.v, A.a, writeE A.e b Q Ans⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · unfold writeAnswer; rw [if_neg (by unfold vaddr; omega), if_neg (by unfold vaddr; omega), h1]
  · unfold writeAnswer; rw [if_neg (by unfold aaddr; omega), if_neg (by unfold aaddr; omega), h2]
  · show writeAnswer m b Q Ans p = writeE A.e b Q Ans p
    unfold writeAnswer writeE
    have c1 : ((p : ℤ) - b).toNat = p - b := by omega
    have c2 : ((p : ℤ) - b - Q.graph.arcs.length).toNat = p - b - Q.graph.arcs.length := by omega
    by_cases a1 : b ≤ p ∧ p < b + Q.graph.arcs.length
    · rw [if_pos (by omega), if_pos a1, c1]
    · rw [if_neg (by omega), if_neg a1]
      by_cases a2 : b + Q.graph.arcs.length ≤ p ∧ p < b + Q.graph.arcs.length + Q.graph.n
      · rw [if_pos (by omega), if_pos a2, c2]
      · rw [if_neg (by omega), if_neg a2, h3]

inductive HS where
  | skip
  | setc (x : Fin NV) (c : ℤ)
  | mov (x y : Fin NV)
  | add (x y z : Fin NV)
  | sub (x y z : Fin NV)
  | mul (x y z : Fin NV)
  | aget (x : Fin NV) (t : Fin NA) (i : Fin NV)
  | aset (t : Fin NA) (i y : Fin NV)
  | eget (x p : Fin NV)
  | eset (p y : Fin NV)
  | flow (q r : Fin NV)
  | seq (a b : HS)
  | ite (c : Fin NV) (a b : HS)
  | loop (c : Fin NV) (body : HS)

def addrCode (t : Fin NA) (i : Fin NV) : Stmt :=
  .seq (bconst TA 32) (.seq (.op (.mul TA TA (vaddr i)))
    (.seq (bconst TB (-(100 + (t : ℤ)))) (.op (.sub TB TB TA))))

def HS.compile : HS → Stmt
  | .skip => .skip
  | .setc x c => bconst (vaddr x) c
  | .mov x y => .seq (.op (.sub TA TA TA)) (.op (.add (vaddr x) (vaddr y) TA))
  | .add x y z => .op (.add (vaddr x) (vaddr y) (vaddr z))
  | .sub x y z => .op (.sub (vaddr x) (vaddr y) (vaddr z))
  | .mul x y z => .op (.mul (vaddr x) (vaddr y) (vaddr z))
  | .aget x t i => .seq (addrCode t i) (.op (.load (vaddr x) TB))
  | .aset t i y => .seq (addrCode t i) (.op (.store TB (vaddr y)))
  | .eget x p => .op (.load (vaddr x) (vaddr p))
  | .eset p y => .op (.store (vaddr p) (vaddr y))
  | .flow q r => .flow (vaddr q) (vaddr r)
  | .seq a b => .seq a.compile b.compile
  | .ite c a b => .ite (vaddr c) a.compile b.compile
  | .loop c b => .loop (vaddr c) b.compile

def Win (W k : ℕ) : Prop := 100 + 32 * k + 32 ≤ 2 ^ (W - 1)

def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

def cC (c : ℤ) : ℕ := (bconst 0 c).size

inductive HExec {W : ℕ} (O : IntegerQuery → IntegerAnswer) :
    HS → St W → ℕ → List IntegerQuery → St W → Prop where
  | skip (A) : HExec O .skip A 0 [] A
  | setc (x c A) : HExec O (.setc x c) A (cC c) [] (A.setv x (BitVec.ofInt W c))
  | mov (x y A) : HExec O (.mov x y) A 2 [] (A.setv x (A.v y))
  | add (x y z A) : HExec O (.add x y z) A 1 [] (A.setv x (A.v y + A.v z))
  | sub (x y z A) : HExec O (.sub x y z) A 1 [] (A.setv x (A.v y - A.v z))
  | mul (x y z A) : HExec O (.mul x y z) A 1 [] (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
      HExec O (.aget x t i) A (cA t) [] (A.setv x (A.a t (A.nat i)))
  | aset (t i y A) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
      HExec O (.aset t i y) A (cA t) [] (A.seta t (A.nat i) (A.v y))
  | eget (x p A) (h0 : 0 ≤ (A.v p).toInt) :
      HExec O (.eget x p) A 1 [] (A.setv x (A.e (A.nat p)))
  | eset (p y A) (h0 : 0 ≤ (A.v p).toInt) :
      HExec O (.eset p y) A 1 [] (A.sete (A.nat p) (A.v y))
  | flow (q r A) (hq : 0 ≤ (A.v q).toInt) (hr : 0 ≤ (A.v r).toInt)
      (valid : (readE A.e (A.nat q)).Valid) :
      HExec O (.flow q r) A
        (4 + 4 * (readE A.e (A.nat q)).graph.arcs.length + 2 * (readE A.e (A.nat q)).graph.n)
        [readE A.e (A.nat q)]
        ⟨A.v, A.a, writeE A.e (A.nat r) (readE A.e (A.nat q)) (O (readE A.e (A.nat q)))⟩
  | seq (a b A A1 A2 t1 t2 tr1 tr2) (ha : HExec O a A t1 tr1 A1) (hb : HExec O b A1 t2 tr2 A2) :
      HExec O (.seq a b) A (t1 + t2) (tr1 ++ tr2) A2
  | iteT (c a b A A' t tr) (hc : (A.v c).toInt < 0) (ha : HExec O a A t tr A') :
      HExec O (.ite c a b) A (t + 1) tr A'
  | iteF (c a b A A' t tr) (hc : ¬ (A.v c).toInt < 0) (hb : HExec O b A t tr A') :
      HExec O (.ite c a b) A (t + 5) tr A'
  | loopF (c body A) (hc : ¬ (A.v c).toInt < 0) : HExec O (.loop c body) A 5 [] A
  | loopT (c body A A1 A2 t1 t2 tr1 tr2) (hc : (A.v c).toInt < 0)
      (hb : HExec O body A t1 tr1 A1) (hrest : HExec O (.loop c body) A1 t2 tr2 A2) :
      HExec O (.loop c body) A (t1 + 5 + t2) (tr1 ++ tr2) A2

theorem bconst_size_indep (d d' : ℤ) (c : ℤ) : (bconst d c).size = (bconst d' c).size := by
  have hn : ∀ n : ℕ, (bnat d n).size = (bnat d' n).size := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [bnat_zero, Stmt.size]
      | k + 1 =>
        rw [bnat_succ, bnat_succ]
        split_ifs <;> simp [Stmt.size, ih ((k + 1) / 2) (by omega)]
  unfold bconst; split_ifs <;> simp [Stmt.size, hn]

theorem toInt_addr {W : ℕ} (v : BitVec W) (t : Fin NA) (h0 : 0 ≤ v.toInt)
    (hw : Win W v.toInt.toNat) :
    (BitVec.ofInt W (-(100 + (t : ℤ))) - BitVec.ofInt W 32 * v).toInt =
      aaddr t v.toInt.toNat := by
  have hv : v = BitVec.ofInt W v.toInt := by simp
  have e : BitVec.ofInt W (-(100 + (t : ℤ))) - BitVec.ofInt W 32 * v =
      BitVec.ofInt W (aaddr t v.toInt.toNat) := by
    conv_lhs => rw [hv]
    rw [← BitVec.ofInt_mul, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    congr 1; unfold aaddr; omega
  rw [e, BitVec.toInt_ofInt]
  unfold Win at hw
  have hW : 1 ≤ W := by
    by_contra hc; push Not at hc; interval_cases W; simp at hw
  have hp : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw' : (100 + 32 * (v.toInt.toNat : ℤ) + 32) ≤ 2 ^ (W - 1) := by exact_mod_cast hw
  unfold aaddr
  have ht' : (t : ℕ) < 32 := t.isLt
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem addrCode_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (m : ℤ → BitVec W) (A : St W)
    (h : Rep m A) (t : Fin NA) (i : Fin NV) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
    ∃ m', Exec hcfg O (addrCode t i) m (addrCode t i).size [] m' ∧ Rep m' A ∧
      (m' TB).toInt = aaddr t (A.nat i) := by
  obtain ⟨m1, E1, v1, o1⟩ := bconst_exec O TA (by decide) (by decide) 32 m
  have E2 := Exec.op (cfg := hcfg) (O := O) (.mul TA TA (vaddr i)) m1
  set m2 := (Op.mul TA TA (vaddr i)).eval m1
  obtain ⟨m3, E3, v3, o3⟩ := bconst_exec O TB (by decide) (by decide) (-(100 + (t : ℤ))) m2
  have E4 := Exec.op (cfg := hcfg) (O := O) (.sub TB TB TA) m3
  have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ E2
    (Exec.seq _ _ _ _ _ _ _ _ _ E3 E4))
  have hTmpA : Tmp TA := by unfold Tmp TA; decide
  have hTmpB : Tmp TB := by unfold Tmp TB; decide
  have hR1 : Rep m1 A := h.of_eq (fun x hx => by
    apply o1 <;> rintro rfl <;> exact hx (by simp [Tmp, TA, TONE, TN]))
  have hR2 : Rep m2 A := hR1.tmp hTmpA _
  have hR3 : Rep m3 A := hR2.of_eq (fun x hx => by
    apply o3 <;> rintro rfl <;> exact hx (by simp [Tmp, TB, TONE, TN]))
  simp only [List.append_nil] at E
  have hs : (addrCode t i).size = (bconst TA 32).size +
      (1 + ((bconst TB (-(100 + (t : ℤ)))).size + 1)) := by simp [addrCode, Stmt.size]
  refine ⟨_, by rw [hs]; exact E, hR3.tmp hTmpB _, ?_⟩
  simp only [Op.eval, upd_same]
  have a3 : m3 TA = m2 TA := o3 TA (by decide) (by decide) (by decide)
  have a2 : m2 TA = BitVec.ofInt W 32 * A.v i := by
    simp only [m2, Op.eval, upd_same, v1]
    rw [hR1.1]
  rw [v3, a3, a2]
  exact toInt_addr (A.v i) t h0 hw

theorem HExec.sim {W : ℕ} {O : IntegerQuery → IntegerAnswer} {s : HS} {A A' : St W} {t : ℕ}
    {tr : List IntegerQuery} (h : HExec O s A t tr A') :
    ∀ m, Rep m A → ∃ m', Exec hcfg O s.compile m t tr m' ∧ Rep m' A' := by
  induction h with
  | skip A => intro m hm; exact ⟨m, Exec.skip m, hm⟩
  | setc x c A =>
    intro m hm
    obtain ⟨m', E, v, o⟩ := bconst_exec O (vaddr x) (by unfold vaddr TONE; omega)
      (by unfold vaddr TN; omega) c m
    refine ⟨m', by rw [cC, bconst_size_indep 0 (vaddr x)]; exact E, ?_⟩
    have : m' = upd (fun y => if y = TONE ∨ y = TN then m' y else m y) (vaddr x) (BitVec.ofInt W c) := by
      funext y; simp only [upd_eq]
      by_cases hy : y = vaddr x
      · rw [if_pos hy, ← v, hy]
      · rw [if_neg hy]; split_ifs with hh
        · rfl
        · push Not at hh; exact o y hy hh.1 hh.2
    rw [this]
    refine Rep.setv (hm.of_eq (fun y hy => ?_)) x _
    rw [if_neg]; rintro (rfl | rfl) <;> exact hy (by simp [Tmp, TONE, TN])
  | mov x y A =>
    intro m hm
    have E := Exec.seq _ _ _ _ _ _ _ _ _ (Exec.op (cfg := hcfg) (O := O) (.sub TA TA TA) m)
      (Exec.op (cfg := hcfg) (O := O) (.add (vaddr x) (vaddr y) TA) _)
    refine ⟨_, by simpa [HS.compile] using E, ?_⟩
    have hT : Tmp TA := by unfold Tmp TA; decide
    have hm1 := hm.tmp hT ((m TA) - (m TA))
    simp only [Op.eval]
    have : upd m TA (m TA - m TA) (vaddr y) + upd m TA (m TA - m TA) TA = A.v y := by
      rw [upd_same, upd_ne _ _ _ _ (tmp_ne_vaddr hT y).symm, BitVec.sub_self, BitVec.add_zero]
      exact hm.1 y
    rw [this]; exact hm1.setv x _
  | add x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | sub x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | mul x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | aget x t i A h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec O m A hm t i h0 hw
    have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.op (cfg := hcfg) (O := O) (.load (vaddr x) TB) m1)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile] using E, ?_⟩
    simp only [Op.eval, hb, R1.2.1]; exact R1.setv x _
  | aset t i y A h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec O m A hm t i h0 hw
    have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.op (cfg := hcfg) (O := O) (.store TB (vaddr y)) m1)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile] using E, ?_⟩
    simp only [Op.eval, hb, R1.1]; exact R1.seta t _ _
  | eget x p A h0 =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]
    have : m (A.v p).toInt = A.e (A.nat p) := by
      rw [← hm.2.2]; unfold St.nat; congr 1; omega
    rw [this]; exact hm.setv x _
  | eset p y A h0 =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]
    have : (A.v p).toInt = ((A.nat p : ℕ) : ℤ) := by unfold St.nat; omega
    rw [this]; exact hm.sete _ _
  | flow q r A hq hr valid =>
    intro m hm
    have hrq := readQuery_rep hm q hq
    have E := Exec.flow (cfg := hcfg) (O := O) (vaddr q) (vaddr r) m (by rw [hrq]; exact valid)
    rw [hrq] at E
    have : (m (vaddr r)).toInt = ((A.nat r : ℕ) : ℤ) := by rw [hm.1]; unfold St.nat; omega
    rw [this] at E
    exact ⟨_, E, hm.write _ _ _⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := iha m hm
    obtain ⟨m2, E2, R2⟩ := ihb m1 R1
    exact ⟨m2, Exec.seq _ _ _ _ _ _ _ _ _ E1 E2, R2⟩
  | iteT c a b A A' t tr hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨m1, Exec.iteT _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1⟩
  | iteF c a b A A' t tr hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨_, Exec.iteF _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1.jump⟩
  | loopF c body A hc =>
    intro m hm
    exact ⟨_, Exec.loopF _ _ _ (by rw [hm.1]; exact hc), hm.jump⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 hc _ _ ihb ihr =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ihb m hm
    obtain ⟨m2, E2, R2⟩ := ihr _ R1.jump
    exact ⟨m2, Exec.loopT _ _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1 E2, R2⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

@[simp] theorem St.setv_v (A : St W) (x : Fin NV) (w : BitVec W) (y : Fin NV) :
    (A.setv x w).v y = if y = x then w else A.v y := by
  simp [St.setv, Function.update_apply]
@[simp] theorem St.setv_a (A : St W) (x : Fin NV) (w : BitVec W) : (A.setv x w).a = A.a := rfl
@[simp] theorem St.setv_e (A : St W) (x : Fin NV) (w : BitVec W) : (A.setv x w).e = A.e := rfl
@[simp] theorem St.seta_v (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : (A.seta t k w).v = A.v := rfl
@[simp] theorem St.seta_e (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : (A.seta t k w).e = A.e := rfl
@[simp] theorem St.seta_a (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) (s : Fin NA) (l : ℕ) :
    (A.seta t k w).a s l = if s = t ∧ l = k then w else A.a s l := by
  simp only [St.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem St.sete_v (A : St W) (n : ℕ) (w : BitVec W) : (A.sete n w).v = A.v := rfl
@[simp] theorem St.sete_a (A : St W) (n : ℕ) (w : BitVec W) : (A.sete n w).a = A.a := rfl
@[simp] theorem St.sete_e (A : St W) (n : ℕ) (w : BitVec W) (p : ℕ) :
    (A.sete n w).e p = if p = n then w else A.e p := by
  simp [St.sete, Function.update_apply]

def seqs : List HS → HS
  | [] => .skip
  | s :: r => .seq s (seqs r)

theorem HExec.seq0 {s1 s2 : HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    (h1 : HExec O s1 A t1 [] A1) (h2 : HExec O s2 A1 t2 [] A2) :
    HExec O (.seq s1 s2) A (t1 + t2) [] A2 := by
  simpa using HExec.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem HExec.seqs_cons {s : HS} {r : List HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    (h1 : HExec O s A t1 [] A1) (h2 : HExec O (seqs r) A1 t2 [] A2) :
    HExec O (seqs (s :: r)) A (t1 + t2) [] A2 := HExec.seq0 h1 h2

theorem HExec.seqs_nil (A : St W) : HExec O (seqs []) A 0 [] A := HExec.skip A

def Runs (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (c : ℕ) (Post : St W → Prop) : Prop :=
  ∃ t A', HExec O s A t [] A' ∧ Post A' ∧ t ≤ c

theorem Runs.seq {s1 s2 : HS} {A : St W} {c1 c2 : ℕ} {P1 P2 : St W → Prop}
    (h1 : Runs O s1 A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O s2 A1 c2 P2) :
    Runs O (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, A1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, E2, p2, ht2⟩ := h2 A1 p1
  exact ⟨t1 + t2, A2, HExec.seq0 E1 E2, p2, by omega⟩

theorem Runs.mono {s : HS} {A : St W} {c c' : ℕ} {P P' : St W → Prop}
    (h : Runs O s A c P) (hc : c ≤ c') (hP : ∀ A', P A' → P' A') : Runs O s A c' P' := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t, A', E, hP _ p, by omega⟩

theorem Runs.ite {c : Fin NV} {a b : HS} {A : St W} {ca cb : ℕ} {P : St W → Prop}
    (ha : (A.v c).toInt < 0 → Runs O a A ca P) (hb : ¬ (A.v c).toInt < 0 → Runs O b A cb P) :
    Runs O (.ite c a b) A (max ca cb + 5) P := by
  by_cases hc : (A.v c).toInt < 0
  · obtain ⟨t, A', E, p, ht⟩ := ha hc
    exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p, by omega⟩
  · obtain ⟨t, A', E, p, ht⟩ := hb hc
    exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem Runs.prim {s : HS} {A A' : St W} {t : ℕ} (h : HExec O s A t [] A') : Runs O s A t (· = A') :=
  ⟨t, A', h, rfl, le_refl _⟩

theorem Runs.skip (A : St W) : Runs O .skip A 0 (· = A) := Runs.prim (HExec.skip A)

theorem hloop_count (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → St W → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → Runs O body A (cost k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → Runs O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      Runs O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, HExec.loopF _ _ _ ?_, h, by simp⟩
    rw [hc k A le_rfl h]; simp
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1, ht1⟩ := hstep k hlt A h
    obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, A2, ?_, p2, ?_⟩
    · have := HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] (by rw [hc k A hlt.le h]; omega) E1 E2
      simpa using this
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem hloop_count' (c : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → St W → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → Runs O body A cost (Inv (k + 1))) :
    ∀ A, Inv 0 A → Runs O (.loop c body) A (N * (cost + 5) + 5) (Inv N) := by
  intro A h
  have := hloop_count (O := O) c body N (fun _ => cost) Inv hc hstep A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem hloop_while (c : Fin NV) (body : HS) (Inv : St W → Prop) (μ : St W → ℕ) (cost : ℕ)
    (hstep : ∀ A, Inv A → (A.v c).toInt < 0 →
      Runs O body A cost (fun A' => Inv A' ∧ μ A' < μ A)) :
    ∀ A, Inv A → Runs O (.loop c body) A (μ A * (cost + 5) + 5)
      (fun A' => Inv A' ∧ ¬ (A'.v c).toInt < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : (A.v c).toInt < 0
    · obtain ⟨t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      refine ⟨t1 + 5 + t2, A2, by simpa using HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] hc E1 E2,
        p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, HExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

def ltS (x y r d : Fin NV) : HS :=
  .ite x (.ite y (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) (.setc r (-1)))
    (.ite y (.setc r 0) (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))))

def eqS (x y r d u : Fin NV) : HS :=
  .seq (.sub d x y) (.ite d (.setc r 0)
    (.seq (.setc u 0) (.seq (.sub u u d) (.ite u (.setc r 0) (.setc r (-1))))))

def bTrue (W : ℕ) : BitVec W := BitVec.ofInt W (-1)
def bFalse (W : ℕ) : BitVec W := BitVec.ofInt W 0

theorem toInt_sub_same_sign {x y : BitVec W} (h : (x.toInt < 0 ↔ y.toInt < 0)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  apply Int.bmod_eq_of_le_mul_two
  · rcases W with _ | W
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (W + 1) : ℕ) : ℤ) = 2 * 2 ^ W := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega
  · rcases W with _ | W
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (W + 1) : ℕ) : ℤ) = 2 * 2 ^ W := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega

theorem Runs.iteT' {c : Fin NV} {a b : HS} {A : St W} {k : ℕ} {P : St W → Prop}
    (hc : (A.v c).toInt < 0) (h : Runs O a A k P) : Runs O (.ite c a b) A (k + 1) P := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem Runs.iteF' {c : Fin NV} {a b : HS} {A : St W} {k : ℕ} {P : St W → Prop}
    (hc : ¬ (A.v c).toInt < 0) (h : Runs O b A k P) : Runs O (.ite c a b) A (k + 5) P := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem cC_m1 : cC (-1) = 6 := by decide
theorem cC_0 : cC 0 = 2 := by decide
theorem cC_1 : cC 1 = 4 := by decide
theorem cA_le (t : Fin NA) : cA t ≤ 30 := by revert t; decide

theorem ltS_runs (x y r d : Fin NV) (hrd : r ≠ d) (hdx : d ≠ x) (hdy : d ≠ y) (A : St W) :
    Runs O (ltS x y r d) A 40 (fun A' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  set P : St W → Prop := fun A' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e with hP
  have hsub : ((A.v x).toInt < 0 ↔ (A.v y).toInt < 0) →
      Runs O (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) A 20 P := by
    intro hs
    have hd := toInt_sub_same_sign hs
    set A1 := A.setv d (A.v x - A.v y) with hA1
    have hA1d : (A1.v d).toInt = (A.v x).toInt - (A.v y).toInt := by simp [A1, hd]
    by_cases hlt : (A.v x).toInt < (A.v y).toInt
    · refine ⟨1 + (cC (-1) + 1), A1.setv r (BitVec.ofInt W (-1)),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteT _ _ _ _ _ _ _ (by rw [hA1d]; omega)
          (HExec.setc r (-1) A1)), ?_, by norm_num [cC_m1]⟩
      refine ⟨by simp [if_pos hlt, bTrue], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl⟩
    · refine ⟨1 + (cC 0 + 5), A1.setv r (BitVec.ofInt W 0),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ (by rw [hA1d]; omega)
          (HExec.setc r 0 A1)), ?_, by norm_num [cC_0]⟩
      refine ⟨by simp [if_neg hlt, bFalse], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl⟩
  unfold ltS
  by_cases hx : (A.v x).toInt < 0 <;> by_cases hy : (A.v y).toInt < 0
  · exact (Runs.iteT' hx (Runs.iteT' hy (hsub (by tauto)))).mono (by omega) (fun _ h => h)
  · refine (Runs.iteT' hx (Runs.iteF' hy (Runs.prim (HExec.setc r (-1) A)))).mono
      (by norm_num [cC_m1]) ?_
    rintro _ rfl
    exact ⟨by simp [if_pos (show (A.v x).toInt < (A.v y).toInt by omega), bTrue],
      fun z hz _ => by simp [hz], rfl, rfl⟩
  · refine (Runs.iteF' hx (Runs.iteT' hy (Runs.prim (HExec.setc r 0 A)))).mono
      (by norm_num [cC_0]) ?_
    rintro _ rfl
    exact ⟨by simp [if_neg (show ¬ (A.v x).toInt < (A.v y).toInt by omega), bFalse],
      fun z hz _ => by simp [hz], rfl, rfl⟩
  · exact (Runs.iteF' hx (Runs.iteF' hy (hsub (by tauto)))).mono (by omega) (fun _ h => h)

theorem bv_eq_of_sub {x y : BitVec W} (h1 : ¬ (x - y).toInt < 0)
    (h2 : ¬ (BitVec.ofInt W 0 - (x - y)).toInt < 0) : x = y := by
  set D := x - y with hD
  have hD0 : D = 0 := by
    by_contra hne
    apply h2
    have hlt : 0 < D.toInt := by
      rcases lt_or_eq_of_le (not_lt.mp h1) with h | h
      · exact h
      · exact absurd (BitVec.toInt_inj.mp (by rw [← h]; simp)) hne
    rw [show BitVec.ofInt W 0 = 0 by simp, zero_sub, BitVec.toInt_neg]
    have hlt2 := BitVec.toInt_lt (x := D)
    rcases W with _ | W
    · simp at hlt hlt2; omega
    · have h2' : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
      rw [Int.bmod_eq_of_le_mul_two] <;> simp only [Nat.add_sub_cancel] at hlt2 <;> push_cast <;> omega
  exact sub_eq_zero.mp hD0

theorem eqS_runs (x y r d u : Fin NV) (hrd : r ≠ d) (hru : r ≠ u) (hdu : d ≠ u) (A : St W) :
    Runs O (eqS x y r d u) A 40 (fun A' =>
      A'.v r = (if A.v x = A.v y then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → z ≠ u → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  unfold eqS
  set A1 := A.setv d (A.v x - A.v y) with hA1
  have hA1d : A1.v d = A.v x - A.v y := by simp [A1]
  by_cases h1 : (A1.v d).toInt < 0
  · have hne : A.v x ≠ A.v y := by
      intro he; rw [hA1d, he, BitVec.sub_self] at h1; simp at h1
    refine ⟨1 + (cC 0 + 1), A1.setv r (BitVec.ofInt W 0),
      HExec.seq0 (HExec.sub d x y A) (HExec.iteT _ _ _ _ _ _ _ h1 (HExec.setc r 0 A1)), ?_,
      by norm_num [cC_0]⟩
    exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' _ => by simp [A1, hz, hz'], rfl, rfl⟩
  · set A2 := A1.setv u (BitVec.ofInt W 0) with hA2
    set A3 := A2.setv u (A2.v u - A2.v d) with hA3
    have hA3u : A3.v u = BitVec.ofInt W 0 - (A.v x - A.v y) := by
      simp [A3, A2, A1, hdu]
    by_cases h2 : (A3.v u).toInt < 0
    · have hne : A.v x ≠ A.v y := by
        intro he; rw [hA3u, he, BitVec.sub_self] at h2; simp at h2
      refine ⟨1 + ((cC 0 + (1 + (cC 0 + 1))) + 5), A3.setv r (BitVec.ofInt W 0),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ h1
          (HExec.seq0 (HExec.setc u 0 A1) (HExec.seq0 (HExec.sub u u d A2)
            (HExec.iteT _ _ _ _ _ _ _ h2 (HExec.setc r 0 A3))))), ?_, by norm_num [cC_0]⟩
      exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''],
        rfl, rfl⟩
    · have he : A.v x = A.v y := bv_eq_of_sub (by rwa [hA1d] at h1) (by rwa [hA3u] at h2)
      refine ⟨1 + ((cC 0 + (1 + (cC (-1) + 5))) + 5), A3.setv r (BitVec.ofInt W (-1)),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ h1
          (HExec.seq0 (HExec.setc u 0 A1) (HExec.seq0 (HExec.sub u u d A2)
            (HExec.iteF _ _ _ _ _ _ _ h2 (HExec.setc r (-1) A3))))), ?_, by norm_num [cC_0, cC_m1]⟩
      exact ⟨by simp [if_pos he, bTrue], fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''],
        rfl, rfl⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure DI where
  kv : Fin NV
  lk : Fin NA
  lv : Fin NA
  oc : Fin NA
  pw : Fin NA
  bk : Fin NA
  bv : Fin NA
  ck : Fin NA
  cv : Fin NA

def DI.arrs (I : DI) : List (Fin NA) := [I.lk, I.lv, I.oc, I.pw, I.bk, I.bv, I.ck, I.cv]

def DI.Good (I : DI) : Prop := I.arrs.Nodup ∧ 23 ≤ I.kv.val

def I0 : DI := ⟨28, 0, 1, 2, 3, 4, 5, 6, 7⟩
def I1 : DI := ⟨29, 8, 9, 10, 11, 12, 13, 14, 15⟩

theorem I0_good : I0.Good := by unfold DI.Good DI.arrs I0; decide
theorem I1_good : I1.Good := by unfold DI.Good DI.arrs I1; decide

def dKEY : Fin NV := 0
def dIN  : Fin NV := 1
def dVAL : Fin NV := 2
def dFND : Fin NV := 3
def dPOS : Fin NV := 4
def dI   : Fin NV := 5
def dC   : Fin NV := 6
def dC2  : Fin NV := 7
def dJ   : Fin NV := 8
def dP   : Fin NV := 9
def dQ   : Fin NV := 10
def dR   : Fin NV := 11
def dS   : Fin NV := 12
def dB   : Fin NV := 13
def dT   : Fin NV := 14
def dX   : Fin NV := 15
def dY   : Fin NV := 16
def dLT  : Fin NV := 17
def dD   : Fin NV := 18
def dO   : Fin NV := 19
def dONE : Fin NV := 20
def dU   : Fin NV := 21
def dV   : Fin NV := 22

def bsearch (I : DI) : HS :=
  seqs [ .setc dP 0,
         .setc dC2 0, .sub dC2 dC2 dI,
         .mov dJ dI,
         .loop dC2 (seqs [ .sub dJ dJ dONE,
                           .aget dS I.pw dJ,
                           .add dT dB dP, .add dT dT dS,
                           .aget dX I.lk dT,
                           ltS dKEY dX dLT dD,
                           .ite dLT .skip (.add dP dP dS),
                           .add dC2 dC2 dONE ]),
         .add dT dB dP,
         .aget dX I.lk dT,
         eqS dX dKEY dLT dD dU,
         .ite dLT (seqs [.setc dFND (-1), .mov dPOS dT, .aget dVAL I.lv dT]) .skip ]

def dget (I : DI) : HS :=
  seqs [ .setc dONE 1, .setc dVAL 0, .setc dFND 0, .setc dPOS 0,
         .setc dI 0, .setc dC 0, .sub dC dC I.kv,
         .loop dC (seqs [ .aget dO I.oc dI,
                          .setc dU 0, .sub dU dU dO,
                          .ite dU (seqs [ .aget dB I.pw dI, .sub dB dB dONE, bsearch I ]) .skip,
                          .add dI dI dONE, .add dC dC dONE ]) ]

def takeL (I : DI) : HS :=
  seqs [ .add dT dB dP, .aget dU I.lk dT, .aset I.ck dR dU, .aget dU I.lv dT, .aset I.cv dR dU,
         .add dP dP dONE ]

def takeB (I : DI) : HS :=
  seqs [ .aget dU I.bk dQ, .aset I.ck dR dU, .aget dU I.bv dQ, .aset I.cv dR dU, .add dQ dQ dONE ]

def dmerge (I : DI) : HS :=
  seqs [ .aget dS I.pw dI, .sub dB dS dONE,
         .setc dP 0, .setc dQ 0, .setc dR 0,
         .setc dC2 0, .sub dC2 dC2 dS, .sub dC2 dC2 dS,
         .loop dC2 (seqs [
             .sub dX dP dS,
             .sub dY dQ dS,
             .ite dX
               (.ite dY
                  (seqs [ .add dT dB dP, .aget dU I.lk dT, .aget dV I.bk dQ, ltS dV dU dLT dD,
                          .ite dLT (takeB I) (takeL I) ])
                  (takeL I))
               (takeB I),
             .add dR dR dONE, .add dC2 dC2 dONE ]) ]

def dcopyCB (I : DI) : HS :=
  seqs [ .setc dR 0, .setc dC2 0, .sub dC2 dC2 dS, .sub dC2 dC2 dS,
         .loop dC2 (seqs [ .aget dU I.ck dR, .aset I.bk dR dU, .aget dU I.cv dR, .aset I.bv dR dU,
                           .add dR dR dONE, .add dC2 dC2 dONE ]) ]

def dplace (I : DI) : HS :=
  seqs [ .aget dS I.pw dI, .sub dB dS dONE, .setc dR 0, .setc dC2 0, .sub dC2 dC2 dS,
         .loop dC2 (seqs [ .add dT dB dR, .aget dU I.bk dR, .aset I.lk dT dU, .aget dU I.bv dR,
                           .aset I.lv dT dU, .add dR dR dONE, .add dC2 dC2 dONE ]) ]

def dinsert (I : DI) : HS :=
  seqs [ .setc dONE 1, .setc dT 0, .aset I.bk dT dKEY, .aset I.bv dT dIN,
         .setc dI 0,
         .aget dO I.oc dI, .setc dU 0, .sub dU dU dO,
         .loop dU (seqs [ dmerge I, dcopyCB I,
                          .setc dO 0, .aset I.oc dI dO,
                          .add dI dI dONE,
                          .aget dO I.oc dI, .setc dU 0, .sub dU dU dO ]),
         dplace I,
         .aset I.oc dI dONE,
         .sub dX dI I.kv,
         .ite dX .skip (seqs [ .aget dY I.pw I.kv, .add dY dY dY, .add I.kv I.kv dONE,
                               .aset I.pw I.kv dY ]) ]

def dset (I : DI) : HS :=
  seqs [ dget I, .ite dFND (.aset I.lv dPOS dIN) (dinsert I) ]

def dreset (I : DI) : HS :=
  seqs [ .setc dONE 1, .setc dI 0, .setc dC 0, .sub dC dC I.kv, .setc dO 0,
         .loop dC (seqs [ .aset I.oc dI dO, .add dI dI dONE, .add dC dC dONE ]),
         .setc I.kv 0, .setc dI 0, .aset I.pw dI dONE ]

variable {W : ℕ}

def DInvL (I : DI) (A : St W) (M : BitVec W → BitVec W) (N : ℕ)
    (L : ℕ → List (BitVec W × BitVec W)) : Prop :=
  A.v I.kv = BitVec.ofNat W (Nat.size N) ∧
  (∀ i, A.a I.oc i = if N.testBit i then 1 else 0) ∧
  (∀ i ≤ Nat.size N, A.a I.pw i = BitVec.ofNat W (2 ^ i)) ∧
  (∀ i, (L i).length = if N.testBit i then 2 ^ i else 0) ∧
  (∀ i, (L i).Pairwise (fun a b => a.1.toInt < b.1.toInt)) ∧
  (∀ i j, j < (L i).length →
    A.a I.lk (2 ^ i - 1 + j) = ((L i).getD j (0, 0)).1 ∧
    A.a I.lv (2 ^ i - 1 + j) = ((L i).getD j (0, 0)).2) ∧
  (∀ i i' e e', e ∈ L i → e' ∈ L i' → e.1 = e'.1 → i = i') ∧
  (∀ i e, e ∈ L i → M e.1 = e.2) ∧
  (∀ k, (∀ i e, e ∈ L i → e.1 ≠ k) → M k = 0)

def DInv (I : DI) (A : St W) (M : BitVec W → BitVec W) (N : ℕ) : Prop :=
  ∃ L, DInvL I A M N L

def DAbsent (I : DI) (A : St W) (M : BitVec W → BitVec W) (N : ℕ) (k : BitVec W) : Prop :=
  ∃ L, DInvL I A M N L ∧ ∀ i e, e ∈ L i → e.1 ≠ k

def DFrame (I : DI) (A A' : St W) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x ≠ I.kv → A'.v x = A.v x) ∧
  (∀ t : Fin NA, t ∉ I.arrs → A'.a t = A.a t) ∧ A'.e = A.e ∧
  A'.v dKEY = A.v dKEY ∧ A'.v dIN = A.v dIN

def cGet : ℕ := 1000
def cIns : ℕ := 4000
def cRes : ℕ := 200

def isum (N : ℕ) : ℕ := ∑ j ∈ Finset.range N, 2 ^ padicValNat 2 (j + 1)

def DGetSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (I : DI), I.Good →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N : ℕ), DInv I A M N → Win W (4 * N + 4) →
      Runs O (dget I) A (cGet * (Nat.size N + 1) ^ 2)
        (fun A' => DInv I A' M N ∧ A'.v dVAL = M (A.v dKEY) ∧ DFrame I A A')

def DGetSpecX : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (I : DI), I.Good →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N : ℕ), DInv I A M N → Win W (4 * N + 4) →
      Runs O (dget I) A (cGet * (Nat.size N + 1) ^ 2)
        (fun A' => DInv I A' M N ∧ A'.v dVAL = M (A.v dKEY) ∧ DFrame I A A' ∧
          ((A'.v dFND).toInt < 0 → ∃ p : ℕ, A'.v dPOS = BitVec.ofNat W p ∧ p < 2 * N + 1 ∧
            ∀ v, DInv I (A'.seta I.lv p v) (Function.update M (A.v dKEY) v) N) ∧
          (¬ (A'.v dFND).toInt < 0 → DAbsent I A' M N (A.v dKEY)))

def DSetSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (I : DI), I.Good →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N : ℕ), DInv I A M N → Win W (4 * N + 8) →
      ∃ N', N ≤ N' ∧ N' ≤ N + 1 ∧
        Runs O (dset I) A (cGet * (Nat.size N + 1) ^ 2 + cIns * (isum N' - isum N) + 50)
          (fun A' => DInv I A' (Function.update M (A.v dKEY) (A.v dIN)) N' ∧ DFrame I A A')

def DResetSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (I : DI), I.Good →
    ∀ (A : St W) (K0 : ℕ), A.v I.kv = BitVec.ofNat W K0 → (∀ i, K0 ≤ i → A.a I.oc i = 0) →
      Win W (K0 + 4) →
      Runs O (dreset I) A (cRes * (K0 + 1)) (fun A' => DInv I A' (fun _ => 0) 0 ∧ DFrame I A A')

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem dg_win_lt {n : ℕ} (h : Win W n) : n < 2 ^ (W - 1) := by unfold Win at h; omega

theorem dg_win_mono {a b : ℕ} (h : Win W a) (hb : b ≤ a) : Win W b := by unfold Win at *; omega

theorem dg_win_W {n : ℕ} (h : Win W n) : 9 ≤ W := by
  unfold Win at h
  by_contra hc
  have : W - 1 ≤ 7 := by omega
  have : 2 ^ (W - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) this
  omega

theorem dg_toInt_ofInt {z : ℤ} (hW : 1 ≤ W) (h1 : -(2 : ℤ) ^ (W - 1) ≤ z) (h2 : z < 2 ^ (W - 1)) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem dg_toInt_nat {n : ℕ} (h : Win W n) : (BitVec.ofInt W (n : ℤ)).toInt = n := by
  have := dg_win_lt h; have := dg_win_W h
  apply dg_toInt_ofInt (by omega)
  · have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
    omega
  · exact_mod_cast dg_win_lt h

theorem dg_ofInt_add (a b : ℤ) : BitVec.ofInt W a + BitVec.ofInt W b = BitVec.ofInt W (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem dg_ofInt_sub (a b : ℤ) : BitVec.ofInt W a - BitVec.ofInt W b = BitVec.ofInt W (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]

theorem dg_ofNat_eq (n : ℕ) : BitVec.ofNat W n = BitVec.ofInt W (n : ℤ) := by
  rw [BitVec.ofInt_natCast]

theorem dg_one_eq : (1 : BitVec W) = BitVec.ofInt W 1 := by
  rw [show ((1 : ℤ)) = ((1 : ℕ) : ℤ) by norm_num, BitVec.ofInt_natCast]; rfl

theorem dg_bTrue_neg (hW : 1 ≤ W) : (bTrue W).toInt < 0 := by
  unfold bTrue
  rw [dg_toInt_ofInt hW] <;> try omega
  · have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
    omega
  · have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
    omega

theorem dg_bFalse_nonneg : ¬ (bFalse W).toInt < 0 := by
  unfold bFalse; simp

theorem dg_setc (x : Fin NV) (c : ℤ) (A : St W) :
    Runs O (.setc x c) A (cC c) (· = A.setv x (BitVec.ofInt W c)) := Runs.prim (HExec.setc x c A)

theorem dg_mov (x y : Fin NV) (A : St W) : Runs O (.mov x y) A 2 (· = A.setv x (A.v y)) :=
  Runs.prim (HExec.mov x y A)

theorem dg_add (x y z : Fin NV) (A : St W) :
    Runs O (.add x y z) A 1 (· = A.setv x (A.v y + A.v z)) := Runs.prim (HExec.add x y z A)

theorem dg_sub (x y z : Fin NV) (A : St W) :
    Runs O (.sub x y z) A 1 (· = A.setv x (A.v y - A.v z)) := Runs.prim (HExec.sub x y z A)

theorem dg_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St W) (n : ℕ)
    (hi : A.v i = BitVec.ofInt W (n : ℤ)) (hw : Win W n) :
    Runs O (.aget x t i) A 30 (· = A.setv x (A.a t n)) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi, dg_toInt_nat hw]; omega
  have hn : A.nat i = n := by unfold St.nat; rw [hi, dg_toInt_nat hw]; simp
  have E := HExec.aget (O := O) x t i A h0 (by rw [hn]; exact hw)
  rw [hn] at E
  exact (Runs.prim E).mono (cA_le t) (fun _ h => h)

theorem Runs.dg_seqs_cons {s : HS} {r : List HS} {A : St W} {c1 c2 : ℕ} {P1 P2 : St W → Prop}
    (h1 : Runs O s A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O (seqs r) A1 c2 P2) :
    Runs O (seqs (s :: r)) A (c1 + c2) P2 := Runs.seq h1 h2

theorem Runs.dg_seqs_nil {A : St W} {P : St W → Prop} (h : P A) : Runs O (seqs []) A 0 P :=
  ⟨0, A, HExec.skip A, h, le_refl _⟩

theorem dg_sorted_lt {L : List (BitVec W × BitVec W)}
    (hs : L.Pairwise (fun a b => a.1.toInt < b.1.toInt)) {j1 j2 : ℕ} (h12 : j1 < j2)
    (h2 : j2 < L.length) :
    (L.getD j1 (0, 0)).1.toInt < (L.getD j2 (0, 0)).1.toInt := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2]
  exact List.pairwise_iff_getElem.mp hs j1 j2 (by omega) h2 h12

theorem dg_sorted_le_iff {L : List (BitVec W × BitVec W)}
    (hs : L.Pairwise (fun a b => a.1.toInt < b.1.toInt)) {j1 j2 : ℕ} (h1 : j1 < L.length)
    (h2 : j2 < L.length) :
    (L.getD j1 (0, 0)).1.toInt ≤ (L.getD j2 (0, 0)).1.toInt ↔ j1 ≤ j2 := by
  constructor
  · intro h; by_contra hc; have := dg_sorted_lt hs (show j2 < j1 by omega) h1; omega
  · intro h; rcases lt_or_eq_of_le h with h | h
    · exact (dg_sorted_lt hs h h2).le
    · rw [h]

theorem dg_sorted_key_unique {L : List (BitVec W × BitVec W)}
    (hs : L.Pairwise (fun a b => a.1.toInt < b.1.toInt)) {a b : BitVec W × BitVec W}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a.1 = b.1) : a = b := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have := hs.1 b hb'; rw [hab] at this; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := hs.1 a ha'; rw [hab] at this; omega
      · exact ih hs.2 ha' hb'

theorem dg_getD_mem {L : List (BitVec W × BitVec W)} {j : ℕ} (h : j < L.length) :
    L.getD j (0, 0) ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem dg_mem_getD {L : List (BitVec W × BitVec W)} {e : BitVec W × BitVec W} (h : e ∈ L) :
    ∃ j, j < L.length ∧ L.getD j (0, 0) = e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩

theorem dg_flat_inj {i i' j j' : ℕ} (hj : j < 2 ^ i) (hj' : j' < 2 ^ i')
    (h : 2 ^ i - 1 + j = 2 ^ i' - 1 + j') : i = i' ∧ j = j' := by
  have p1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have p2 : 1 ≤ 2 ^ i' := Nat.one_le_two_pow
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hl | he | hg
    · have : 2 ^ (i + 1) ≤ 2 ^ i' := Nat.pow_le_pow_right (by norm_num) hl
      rw [pow_succ] at this; omega
    · exact he
    · have : 2 ^ (i' + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hg
      rw [pow_succ] at this; omega
  subst hii; exact ⟨rfl, by omega⟩

theorem dg_update (I : DI) (hI : I.Good) {A : St W} {M : BitVec W → BitVec W} {N : ℕ}
    {L : ℕ → List (BitVec W × BitVec W)} (h : DInvL I A M N L) {i j : ℕ}
    (hj : j < (L i).length) (v : BitVec W) :
    DInv I (A.seta I.lv (2 ^ i - 1 + j) v)
      (Function.update M ((L i).getD j (0, 0)).1 v) N := by
  obtain ⟨hkv, hoc, hpw, hlen, hsort, harr, huniq, hM, hM0⟩ := h
  set k := ((L i).getD j (0, 0)).1 with hk
  have hnd := hI.1
  simp only [DI.arrs, List.nodup_cons, List.mem_cons, List.mem_singleton, not_or,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
  have hlv_oc : I.oc ≠ I.lv := fun e => hnd.2.1.1 e.symm
  have hlv_pw : I.pw ≠ I.lv := fun e => hnd.2.1.2.1 e.symm
  have hlv_lk : I.lk ≠ I.lv := hnd.1.1
  let L' : ℕ → List (BitVec W × BitVec W) := Function.update L i ((L i).set j (k, v))
  have hlen' : ∀ i', (L' i').length = (L i').length := by
    intro i'; by_cases h : i' = i
    · subst h; simp [L']
    · simp [L', h]
  have hget' : ∀ i' m, m < (L i').length → (L' i').getD m (0, 0) =
      if i' = i ∧ m = j then (k, v) else (L i').getD m (0, 0) := by
    intro i' m hm
    by_cases h : i' = i
    · subst h
      simp only [L', Function.update_self, true_and]
      rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_set,
        List.getD_eq_getElem _ _ hm]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [Ne.symm hmj, hmj]
    · simp [L', h]
  have hkey' : ∀ i' m, m < (L i').length →
      ((L' i').getD m (0, 0)).1 = ((L i').getD m (0, 0)).1 := by
    intro i' m hm; rw [hget' i' m hm]
    split_ifs with hh
    · obtain ⟨rfl, rfl⟩ := hh; rfl
    · rfl

  have hpos : ∀ i' m, m < (L i').length → ((L i').getD m (0, 0)).1 = k → i' = i ∧ m = j := by
    intro i' m hm hmk
    have hii : i' = i := huniq i' i _ _ (dg_getD_mem hm) (dg_getD_mem hj) (by rw [hmk])
    subst hii
    refine ⟨rfl, ?_⟩
    by_contra hmj
    rcases lt_or_gt_of_ne hmj with hl | hl
    · have := dg_sorted_lt (hsort i') hl hj; rw [hmk] at this; exact lt_irrefl _ this
    · have := dg_sorted_lt (hsort i') hl hm; rw [hmk] at this; exact lt_irrefl _ this
  refine ⟨L', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hkv
  · intro i'; simp only [St.seta_a, hlv_oc, false_and, if_false]; exact hoc i'
  · intro i' hi'; simp only [St.seta_a, hlv_pw, false_and, if_false]; exact hpw i' hi'
  · intro i'; rw [hlen']; exact hlen i'
  · intro i'
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < (L i').length := by rw [← hlen']; exact ha
    have hb' : b < (L i').length := by rw [← hlen']; exact hb
    have e1 := hkey' i' a ha'; have e2 := hkey' i' b hb'
    rw [List.getD_eq_getElem _ _ ha] at e1
    rw [List.getD_eq_getElem _ _ hb] at e2
    rw [e1, e2]
    exact dg_sorted_lt (hsort i') hab hb'
  · intro i' j' hj'
    rw [hlen'] at hj'
    simp only [St.seta_a, hlv_lk, false_and, if_false]
    refine ⟨by rw [hkey' i' j' hj']; exact (harr i' j' hj').1, ?_⟩
    rw [hget' i' j' hj']
    by_cases hh : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hh; simp
    · rw [if_neg hh, if_neg]
      · exact (harr i' j' hj').2
      · rintro ⟨-, hidx⟩
        have hjl : j < 2 ^ i := by have := hlen i; split_ifs at this <;> omega
        have hjl' : j' < 2 ^ i' := by have := hlen i'; split_ifs at this <;> omega
        exact hh (by obtain ⟨a, b⟩ := dg_flat_inj hjl' hjl hidx; exact ⟨a, b⟩)
  · intro i1 i2 e e' he he' hee
    obtain ⟨m1, hm1, rfl⟩ := dg_mem_getD he
    obtain ⟨m2, hm2, rfl⟩ := dg_mem_getD he'
    rw [hlen'] at hm1 hm2
    rw [hkey' i1 m1 hm1, hkey' i2 m2 hm2] at hee
    exact huniq i1 i2 _ _ (dg_getD_mem hm1) (dg_getD_mem hm2) hee
  · intro i' e he
    obtain ⟨m, hm, rfl⟩ := dg_mem_getD he
    rw [hlen'] at hm
    rw [hget' i' m hm]
    split_ifs with hh
    · simp
    · have hne : ((L i').getD m (0, 0)).1 ≠ k := fun hmk => hh (hpos i' m hm hmk)
      rw [Function.update_of_ne hne]; exact hM i' _ (dg_getD_mem hm)
  · intro k' hk'
    have hkk : k ≠ k' := by
      have hnew : (k, v) ∈ L' i := by
        have hjl : j < (L' i).length := by rw [hlen']; exact hj
        have := dg_getD_mem hjl
        rwa [hget' i j hj, if_pos ⟨rfl, rfl⟩] at this
      exact hk' i (k, v) hnew
    rw [Function.update_of_ne (Ne.symm hkk)]
    apply hM0
    intro i' e he
    obtain ⟨m, hm, rfl⟩ := dg_mem_getD he
    have hm' : m < (L' i').length := by rw [hlen']; exact hm
    have := hk' i' _ (dg_getD_mem hm')
    rwa [hkey' i' m hm] at this

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def dg_lpScr : List (Fin NV) := [dP, dC2, dJ, dS, dT, dX, dLT, dD]

def dg_bsScr : List (Fin NV) := [dP, dC2, dJ, dS, dT, dX, dLT, dD, dU, dFND, dPOS, dVAL]

theorem dg_keep_setv {S : List (Fin NV)} {A A0 : St W} (h : ∀ z, z ∉ S → A.v z = A0.v z)
    (x : Fin NV) (hx : x ∈ S) (w : BitVec W) : ∀ z, z ∉ S → (A.setv x w).v z = A0.v z := by
  intro z hz
  rw [St.setv_v, if_neg (by rintro rfl; exact hz hx)]; exact h z hz

def dg_BInv (A0 : St W) (i : ℕ) (Li : List (BitVec W × BitVec W)) (k : ℕ) (A : St W) : Prop :=
  A.a = A0.a ∧ A.e = A0.e ∧ (∀ z, z ∉ dg_lpScr → A.v z = A0.v z) ∧
  A.v dC2 = BitVec.ofInt W ((k : ℤ) - i) ∧ A.v dJ = BitVec.ofInt W ((i - k : ℕ) : ℤ) ∧
  ∃ p : ℕ, A.v dP = BitVec.ofInt W (p : ℤ) ∧ p + 2 ^ (i - k) ≤ 2 ^ i ∧
    ∀ j0, j0 < 2 ^ i → (Li.getD j0 (0, 0)).1 = A0.v dKEY → p ≤ j0 ∧ j0 < p + 2 ^ (i - k)


theorem dg_bs_step (I : DI) (A0 : St W) (i : ℕ) (Li : List (BitVec W × BitVec W))
    (hw : Win W (2 ^ (i + 1)))
    (hB : A0.v dB = BitVec.ofInt W ((2 ^ i - 1 : ℕ) : ℤ)) (hONE : A0.v dONE = BitVec.ofInt W 1)
    (hpw : ∀ j < i, A0.a I.pw j = BitVec.ofNat W (2 ^ j))
    (hlen : Li.length = 2 ^ i) (hsort : Li.Pairwise (fun a b => a.1.toInt < b.1.toInt))
    (hlk : ∀ j < 2 ^ i, A0.a I.lk (2 ^ i - 1 + j) = (Li.getD j (0, 0)).1)
    (k : ℕ) (hk : k < i) (A : St W) (hA : dg_BInv A0 i Li k A) :
    Runs O (seqs [ .sub dJ dJ dONE,
                   .aget dS I.pw dJ,
                   .add dT dB dP, .add dT dT dS,
                   .aget dX I.lk dT,
                   ltS dKEY dX dLT dD,
                   .ite dLT .skip (.add dP dP dS),
                   .add dC2 dC2 dONE ]) A 110 (dg_BInv A0 i Li (k + 1)) := by
  obtain ⟨ha, he, hz, hc2, hj, p, hp, hpb, hjp⟩ := hA
  have hW := dg_win_W hw
  have hone : A.v dONE = BitVec.ofInt W 1 := by rw [hz dONE (by decide), hONE]
  have hBv : A.v dB = BitVec.ofInt W ((2 ^ i - 1 : ℕ) : ℤ) := by rw [hz dB (by decide), hB]
  have hkey : A.v dKEY = A0.v dKEY := hz dKEY (by decide)
  set S := 2 ^ (i - k - 1) with hS
  have hS1 : 1 ≤ S := Nat.one_le_two_pow
  have hSS : 2 ^ (i - k) = 2 * S := by
    rw [hS, ← pow_succ']; congr 1; omega
  have hSS' : 2 ^ (i - (k + 1)) = S := by rw [hS]; congr 1
  have h2i : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hpi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hii : i < 2 ^ i := Nat.lt_two_pow_self
  refine Runs.mono (c := 1 + (30 + (1 + (1 + (30 + (40 + (6 + (1 + 0)))))))) ?_ (by norm_num)
    (fun _ h => h)
  refine Runs.dg_seqs_cons (dg_sub dJ dJ dONE A) (fun A1 h1 => ?_); subst h1
  have hJ1 : (A.setv dJ (A.v dJ - A.v dONE)).v dJ = BitVec.ofInt W ((i - k - 1 : ℕ) : ℤ) := by
    (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hj, hone, dg_ofInt_sub]; congr 1; omega
  have hwJ : Win W (i - k - 1) := dg_win_mono hw (by omega)
  refine Runs.dg_seqs_cons (dg_aget dS I.pw dJ _ _ hJ1 hwJ) (fun A2 h2 => ?_); subst h2
  refine Runs.dg_seqs_cons (dg_add dT dB dP _) (fun A3 h3 => ?_); subst h3
  refine Runs.dg_seqs_cons (dg_add dT dT dS _) (fun A4 h4 => ?_); subst h4
  have hSv : A.a I.pw (i - k - 1) = BitVec.ofInt W (S : ℤ) := by
    rw [ha, hpw _ (by omega), dg_ofNat_eq]
  generalize hA4 : ((((A.setv dJ (A.v dJ - A.v dONE)).setv dS
    ((A.setv dJ (A.v dJ - A.v dONE)).a I.pw (i - k - 1))).setv dT
    ((((A.setv dJ (A.v dJ - A.v dONE)).setv dS
    ((A.setv dJ (A.v dJ - A.v dONE)).a I.pw (i - k - 1)))).v dB +
    (((A.setv dJ (A.v dJ - A.v dONE)).setv dS
    ((A.setv dJ (A.v dJ - A.v dONE)).a I.pw (i - k - 1)))).v dP))) = A4
  have hT4 : (A4.setv dT (A4.v dT + A4.v dS)).v dT =
      BitVec.ofInt W ((2 ^ i - 1 + (p + S) : ℕ) : ℤ) := by
    rw [← hA4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte])
    rw [hSv, hBv, hp, dg_ofInt_add, dg_ofInt_add]; congr 1; push_cast; ring
  have hA4a : A4.a = A.a := by rw [← hA4]; rfl
  have hA4v : ∀ z, z ≠ dJ → z ≠ dS → z ≠ dT → A4.v z = A.v z := by
    intro z h1 h2 h3; rw [← hA4]; simp [St.setv_v, h1, h2, h3]
  have hA4J : A4.v dJ = BitVec.ofInt W ((i - k - 1 : ℕ) : ℤ) := by
    rw [← hA4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hj, hone, dg_ofInt_sub]; congr 1; omega
  have hA4S : A4.v dS = BitVec.ofInt W (S : ℤ) := by rw [← hA4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hSv
  have hwT : Win W (2 ^ i - 1 + (p + S)) := dg_win_mono hw (by omega)
  refine Runs.dg_seqs_cons (dg_aget dX I.lk dT _ _ hT4 hwT) (fun A5 h5 => ?_); subst h5
  generalize hA5 : (A4.setv dT (A4.v dT + A4.v dS)).setv dX
    ((A4.setv dT (A4.v dT + A4.v dS)).a I.lk (2 ^ i - 1 + (p + S))) = A5
  have hX : A5.v dX = (Li.getD (p + S) (0, 0)).1 := by
    rw [← hA5]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hA4a, ha]; exact hlk _ (by omega)
  have hA5v : ∀ z, z ≠ dJ → z ≠ dS → z ≠ dT → z ≠ dX → A5.v z = A.v z := by
    intro z h1 h2 h3 h4; rw [← hA5]; simp [St.setv_v, h3, h4]; exact hA4v z h1 h2 h3
  have hA5a : A5.a = A.a := by rw [← hA5, ← hA4a]; rfl
  have hA5e : A5.e = A.e := by rw [← hA5, ← hA4]; rfl
  have hA5J : A5.v dJ = BitVec.ofInt W ((i - k - 1 : ℕ) : ℤ) := by
    rw [← hA5]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hA4J
  have hA5S : A5.v dS = BitVec.ofInt W (S : ℤ) := by rw [← hA5]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hA4S
  have hK5 : A5.v dKEY = A0.v dKEY := by rw [hA5v dKEY (by decide) (by decide) (by decide) (by decide), hkey]
  refine Runs.dg_seqs_cons (ltS_runs dKEY dX dLT dD (by decide) (by decide) (by decide) A5)
    (fun A6 h6 => ?_)
  obtain ⟨h6lt, h6z, h6a, h6e⟩ := h6
  rw [hK5, hX] at h6lt
  have hfr6 : ∀ z, z ∉ dg_lpScr → A6.v z = A0.v z := by
    intro z hz'
    have n1 : z ≠ dLT := by rintro rfl; exact hz' (by decide)
    have n2 : z ≠ dD := by rintro rfl; exact hz' (by decide)
    have n3 : z ≠ dJ := by rintro rfl; exact hz' (by decide)
    have n4 : z ≠ dS := by rintro rfl; exact hz' (by decide)
    have n5 : z ≠ dT := by rintro rfl; exact hz' (by decide)
    have n6 : z ≠ dX := by rintro rfl; exact hz' (by decide)
    rw [h6z z n1 n2, hA5v z n3 n4 n5 n6, hz z hz']
  have hc6 : A6.v dC2 = BitVec.ofInt W ((k : ℤ) - i) := by
    rw [h6z dC2 (by decide) (by decide), hA5v dC2 (by decide) (by decide) (by decide) (by decide), hc2]
  have hJ6 : A6.v dJ = BitVec.ofInt W ((i - (k + 1) : ℕ) : ℤ) := by
    rw [h6z dJ (by decide) (by decide), hA5J]; congr 2
  have hP6 : A6.v dP = BitVec.ofInt W (p : ℤ) := by
    rw [h6z dP (by decide) (by decide), hA5v dP (by decide) (by decide) (by decide) (by decide), hp]
  have hS6 : A6.v dS = BitVec.ofInt W (S : ℤ) := by rw [h6z dS (by decide) (by decide), hA5S]
  have hone6 : A6.v dONE = BitVec.ofInt W 1 := by rw [hfr6 dONE (by decide), hONE]
  have ha6 : A6.a = A0.a := by rw [h6a, hA5a, ha]
  have he6 : A6.e = A0.e := by rw [h6e, hA5e, he]
  have hlenPS : p + S < Li.length := by omega

  have fin : ∀ (B : St W) (q : ℕ), B.a = A0.a → B.e = A0.e →
      (∀ z, z ∉ dg_lpScr → B.v z = A0.v z) → B.v dC2 = BitVec.ofInt W ((k : ℤ) - i) →
      B.v dJ = BitVec.ofInt W ((i - (k + 1) : ℕ) : ℤ) → B.v dP = BitVec.ofInt W (q : ℤ) →
      q + S ≤ 2 ^ i →
      (∀ j0, j0 < 2 ^ i → (Li.getD j0 (0, 0)).1 = A0.v dKEY → q ≤ j0 ∧ j0 < q + S) →
      Runs O (seqs [.add dC2 dC2 dONE]) B (1 + 0) (dg_BInv A0 i Li (k + 1)) := by
    intro B q hBa hBe hBz hBc hBJ hBP hq hqj
    refine Runs.dg_seqs_cons (dg_add dC2 dC2 dONE B) (fun B1 h1 => ?_); subst h1
    refine Runs.dg_seqs_nil ⟨hBa, hBe, dg_keep_setv hBz _ (by decide) _, ?_, ?_, q, ?_, ?_, ?_⟩
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hBc, hBz dONE (by decide), hONE, dg_ofInt_add]; congr 1; push_cast; ring
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hBJ
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hBP
    · rw [hSS']; exact hq
    · rw [hSS']; exact hqj
  by_cases hlt : (A0.v dKEY).toInt < (Li.getD (p + S) (0, 0)).1.toInt
  · rw [if_pos hlt] at h6lt
    refine Runs.dg_seqs_cons ((Runs.iteT' (by rw [h6lt]; exact dg_bTrue_neg (by omega))
      (Runs.skip A6)).mono (by norm_num) (fun _ h => h)) (fun A7 h7 => ?_)
    subst A7
    refine fin A6 p ha6 he6 hfr6 hc6 hJ6 hP6 (by omega) ?_
    intro j0 hj0 hkj
    obtain ⟨h1, h2⟩ := hjp j0 hj0 hkj
    refine ⟨h1, ?_⟩
    by_contra hc
    have := (dg_sorted_le_iff hsort hlenPS (by omega : j0 < Li.length)).mpr (by omega)
    rw [hkj] at this; omega
  · rw [if_neg hlt] at h6lt
    refine Runs.dg_seqs_cons ((Runs.iteF' (by rw [h6lt]; exact dg_bFalse_nonneg)
      (dg_add dP dP dS A6)).mono (le_refl _) (fun _ h => h)) (fun A7 h7 => ?_)
    subst h7
    refine fin _ (p + S) ha6 he6 (dg_keep_setv hfr6 _ (by decide) _) (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hc6)
      (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hJ6) (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hP6, hS6, dg_ofInt_add]; push_cast; ring_nf)
      (by omega) ?_
    intro j0 hj0 hkj
    obtain ⟨h1, h2⟩ := hjp j0 hj0 hkj
    refine ⟨?_, by omega⟩
    have hle : (Li.getD (p + S) (0, 0)).1.toInt ≤ (Li.getD j0 (0, 0)).1.toInt := by
      rw [hkj]; omega
    exact (dg_sorted_le_iff hsort hlenPS (by omega)).mp hle

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem dg_bsearch (I : DI) (A0 : St W) (i : ℕ) (Li : List (BitVec W × BitVec W))
    (hw : Win W (2 ^ (i + 1)))
    (hI : A0.v dI = BitVec.ofInt W (i : ℤ))
    (hB : A0.v dB = BitVec.ofInt W ((2 ^ i - 1 : ℕ) : ℤ)) (hONE : A0.v dONE = BitVec.ofInt W 1)
    (hpw : ∀ j < i, A0.a I.pw j = BitVec.ofNat W (2 ^ j))
    (hlen : Li.length = 2 ^ i) (hsort : Li.Pairwise (fun a b => a.1.toInt < b.1.toInt))
    (hlk : ∀ j < 2 ^ i, A0.a I.lk (2 ^ i - 1 + j) = (Li.getD j (0, 0)).1)
    (hlv : ∀ j < 2 ^ i, A0.a I.lv (2 ^ i - 1 + j) = (Li.getD j (0, 0)).2) :
    Runs O (bsearch I) A0 (115 * i + 130) (fun A' =>
      A'.a = A0.a ∧ A'.e = A0.e ∧ (∀ z, z ∉ dg_bsScr → A'.v z = A0.v z) ∧
      (∀ j0, j0 < 2 ^ i → (Li.getD j0 (0, 0)).1 = A0.v dKEY →
        A'.v dFND = bTrue W ∧ A'.v dPOS = BitVec.ofInt W ((2 ^ i - 1 + j0 : ℕ) : ℤ) ∧
        A'.v dVAL = (Li.getD j0 (0, 0)).2) ∧
      ((∀ j0, j0 < 2 ^ i → (Li.getD j0 (0, 0)).1 ≠ A0.v dKEY) →
        A'.v dFND = A0.v dFND ∧ A'.v dPOS = A0.v dPOS ∧ A'.v dVAL = A0.v dVAL)) := by
  have hW := dg_win_W hw
  have hpi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hii : i < 2 ^ i := Nat.lt_two_pow_self
  have h2i : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hwl := dg_win_lt hw
  have hiW : (i : ℤ) < 2 ^ (W - 1) := by
    have : i < 2 ^ (W - 1) := by omega
    exact_mod_cast this
  unfold bsearch
  refine Runs.mono (c := cC 0 + (cC 0 + (1 + (2 + ((i * (110 + 5) + 5) +
    (1 + (30 + (40 + (39 + 0))))))))) ?_ (by rw [cC_0]; ring_nf; omega) (fun _ h => h)
  refine Runs.dg_seqs_cons (dg_setc dP 0 A0) (fun A1 h1 => ?_); subst h1
  refine Runs.dg_seqs_cons (dg_setc dC2 0 _) (fun A2 h2 => ?_); subst h2
  refine Runs.dg_seqs_cons (dg_sub dC2 dC2 dI _) (fun A3 h3 => ?_); subst h3
  refine Runs.dg_seqs_cons (dg_mov dJ dI _) (fun A4 h4 => ?_); subst h4
  have hc : ∀ k (A : St W), k ≤ i → dg_BInv A0 i Li k A → (A.v dC2).toInt = (k : ℤ) - i := by
    intro k A hk h
    rw [h.2.2.2.1]
    apply dg_toInt_ofInt (by omega) <;> omega
  refine Runs.dg_seqs_cons (hloop_count' dC2 _ i 110 (dg_BInv A0 i Li) hc
    (fun k hk A hA => dg_bs_step I A0 i Li hw hB hONE hpw hlen hsort hlk k hk A hA) _ ?_)
    (fun A5 h5 => ?_)
  · refine ⟨rfl, rfl, dg_keep_setv (dg_keep_setv (dg_keep_setv (dg_keep_setv (fun _ _ => rfl)
      dP (by decide) _) dC2 (by decide) _) dC2 (by decide) _) dJ (by decide) _, ?_, ?_, 0, ?_, ?_, ?_⟩
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hI, dg_ofInt_sub]; simp
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hI]; simp
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); simp
    · simp
    · intro j0 hj0 _; simp; exact hj0
  obtain ⟨ha, he, hz, hc2, hj, p, hp, hpb, hjp⟩ := h5
  simp only [Nat.sub_self, pow_zero] at hpb hjp
  have hkey : A5.v dKEY = A0.v dKEY := hz dKEY (by decide)
  have hBv : A5.v dB = BitVec.ofInt W ((2 ^ i - 1 : ℕ) : ℤ) := by rw [hz dB (by decide), hB]
  refine Runs.dg_seqs_cons (dg_add dT dB dP A5) (fun A6 h6 => ?_); subst h6
  have hT : (A5.setv dT (A5.v dB + A5.v dP)).v dT = BitVec.ofInt W ((2 ^ i - 1 + p : ℕ) : ℤ) := by
    (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hBv, hp, dg_ofInt_add]; push_cast; ring_nf
  refine Runs.dg_seqs_cons (dg_aget dX I.lk dT _ _ hT (dg_win_mono hw (by omega))) (fun A7 h7 => ?_)
  subst h7
  generalize hB7 : (A5.setv dT (A5.v dB + A5.v dP)).setv dX
    ((A5.setv dT (A5.v dB + A5.v dP)).a I.lk (2 ^ i - 1 + p)) = B7
  have hX : B7.v dX = (Li.getD p (0, 0)).1 := by
    rw [← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [ha]; exact hlk p (by omega)
  have hK7 : B7.v dKEY = A0.v dKEY := by rw [← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hkey
  have hT7 : B7.v dT = BitVec.ofInt W ((2 ^ i - 1 + p : ℕ) : ℤ) := by rw [← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hT
  have ha7 : B7.a = A0.a := by rw [← hB7, ← ha]; rfl
  have he7 : B7.e = A0.e := by rw [← hB7, ← he]; rfl
  have hz7 : ∀ z, z ∉ dg_bsScr → B7.v z = A0.v z := by
    intro z hz'
    have n1 : z ≠ dT := by rintro rfl; exact hz' (by decide)
    have n2 : z ≠ dX := by rintro rfl; exact hz' (by decide)
    rw [← hB7]; simp only [St.setv_v, if_neg n1, if_neg n2]
    exact hz z (fun hm => hz' (by revert hm; unfold dg_lpScr dg_bsScr; simp; tauto))
  refine Runs.dg_seqs_cons (eqS_runs dX dKEY dLT dD dU (by decide) (by decide) (by decide) B7)
    (fun A8 h8 => ?_)
  obtain ⟨h8lt, h8z, h8a, h8e⟩ := h8
  rw [hX, hK7] at h8lt
  have hz8 : ∀ z, z ∉ dg_bsScr → A8.v z = A0.v z := by
    intro z hz'
    have n1 : z ≠ dLT := by rintro rfl; exact hz' (by decide)
    have n2 : z ≠ dD := by rintro rfl; exact hz' (by decide)
    have n3 : z ≠ dU := by rintro rfl; exact hz' (by decide)
    rw [h8z z n1 n2 n3, hz7 z hz']
  have hT8 : A8.v dT = BitVec.ofInt W ((2 ^ i - 1 + p : ℕ) : ℤ) := by
    rw [h8z dT (by decide) (by decide) (by decide), hT7]
  have ha8 : A8.a = A0.a := by rw [h8a, ha7]
  have he8 : A8.e = A0.e := by rw [h8e, he7]
  have hF8 : A8.v dFND = A0.v dFND := by
    rw [h8z dFND (by decide) (by decide) (by decide), ← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hz dFND (by decide)
  have hP8 : A8.v dPOS = A0.v dPOS := by
    rw [h8z dPOS (by decide) (by decide) (by decide), ← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hz dPOS (by decide)
  have hV8 : A8.v dVAL = A0.v dVAL := by
    rw [h8z dVAL (by decide) (by decide) (by decide), ← hB7]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hz dVAL (by decide)
  have huniq : ∀ j0, j0 < 2 ^ i → (Li.getD j0 (0, 0)).1 = A0.v dKEY → j0 = p := by
    intro j0 hj0 hk; have := hjp j0 hj0 hk; omega
  by_cases heq : (Li.getD p (0, 0)).1 = A0.v dKEY
  · rw [if_pos heq] at h8lt
    refine Runs.dg_seqs_cons ((Runs.iteT' (by rw [h8lt]; exact dg_bTrue_neg (by omega))
      (Runs.dg_seqs_cons (dg_setc dFND (-1) A8) (fun B1 e1 => by
        subst e1
        exact Runs.dg_seqs_cons (dg_mov dPOS dT _) (fun B2 e2 => by
          subst e2
          exact Runs.dg_seqs_cons (dg_aget dVAL I.lv dT _ (2 ^ i - 1 + p) (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hT8)
            (dg_win_mono hw (by omega))) (fun B3 e3 => Runs.dg_seqs_nil e3))))).mono
      (by rw [cC_m1]) (fun _ h => h)) (fun A9 h9 => ?_)
    subst h9
    refine Runs.dg_seqs_nil ⟨by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact ha8, by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact he8, ?_, ?_, ?_⟩
    · exact dg_keep_setv (dg_keep_setv (dg_keep_setv hz8 dFND (by decide) _) dPOS (by decide) _)
        dVAL (by decide) _
    · intro j0 hj0 hk
      obtain rfl := huniq j0 hj0 hk
      refine ⟨by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rfl, by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hT8, ?_⟩
      (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [ha8]; exact hlv j0 (by omega)
    · intro hn; exact absurd heq (hn p (by omega))
  · rw [if_neg heq] at h8lt
    refine Runs.dg_seqs_cons ((Runs.iteF' (by rw [h8lt]; exact dg_bFalse_nonneg)
      (Runs.skip A8)).mono (by norm_num) (fun _ h => h)) (fun A9 h9 => ?_)
    subst A9
    refine Runs.dg_seqs_nil ⟨ha8, he8, hz8, ?_, fun _ => ⟨hF8, hP8, hV8⟩⟩
    intro j0 hj0 hk
    obtain rfl := huniq j0 hj0 hk
    exact absurd hk heq

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def dg_Keep (z : Fin NV) : Prop := 23 ≤ z.val ∨ z = dKEY ∨ z = dIN

theorem dg_keep_ne {z x : Fin NV} (hz : dg_Keep z) (hx : x.val < 23) (h1 : x ≠ dKEY)
    (h2 : x ≠ dIN) : z ≠ x := by
  rintro rfl; rcases hz with h | h | h
  · omega
  · exact h1 h
  · exact h2 h

theorem dg_keep_nmem_bs : ∀ z : Fin NV, dg_Keep z → z ∉ dg_bsScr := by
  unfold dg_Keep dg_bsScr; decide

def dg_Cl (A00 : St W) (L : ℕ → List (BitVec W × BitVec W)) (k : ℕ) (A : St W) : Prop :=
  (A.v dFND = bFalse W ∧ A.v dVAL = BitVec.ofInt W 0 ∧
      ∀ i < k, ∀ e ∈ L i, e.1 ≠ A00.v dKEY) ∨
  (A.v dFND = bTrue W ∧ ∃ i j, i < k ∧ j < (L i).length ∧
      ((L i).getD j (0, 0)).1 = A00.v dKEY ∧ A.v dVAL = ((L i).getD j (0, 0)).2 ∧
      A.v dPOS = BitVec.ofInt W ((2 ^ i - 1 + j : ℕ) : ℤ))

def dg_OInv (A00 : St W) (N : ℕ) (L : ℕ → List (BitVec W × BitVec W)) (k : ℕ)
    (A : St W) : Prop :=
  A.a = A00.a ∧ A.e = A00.e ∧ (∀ z, dg_Keep z → A.v z = A00.v z) ∧
  A.v dONE = BitVec.ofInt W 1 ∧ A.v dI = BitVec.ofInt W (k : ℤ) ∧
  A.v dC = BitVec.ofInt W ((k : ℤ) - Nat.size N) ∧ dg_Cl A00 L k A

theorem dg_Cl_congr {A00 A A' : St W} {L : ℕ → List (BitVec W × BitVec W)} {k : ℕ}
    (h : dg_Cl A00 L k A) (h1 : A'.v dFND = A.v dFND) (h2 : A'.v dVAL = A.v dVAL)
    (h3 : A'.v dPOS = A.v dPOS) : dg_Cl A00 L k A' := by
  unfold dg_Cl; rw [h1, h2, h3]; exact h

theorem dg_Cl_empty {A00 A : St W} {L : ℕ → List (BitVec W × BitVec W)} {k : ℕ}
    (h : dg_Cl A00 L k A) (he : L k = []) : dg_Cl A00 L (k + 1) A := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, i, j, hi, hj, h4, h5, h6⟩
  · refine Or.inl ⟨h1, h2, fun i hi e he' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h3 i hi e he'
    · rw [he] at he'; simp at he'
  · exact Or.inr ⟨h1, i, j, by omega, hj, h4, h5, h6⟩

theorem dg_Cl_level {A00 A A' : St W} {L : ℕ → List (BitVec W × BitVec W)} {k : ℕ}
    (h : dg_Cl A00 L k A) (hlen : (L k).length = 2 ^ k)
    (hF : ∀ j0, j0 < 2 ^ k → ((L k).getD j0 (0, 0)).1 = A00.v dKEY →
        A'.v dFND = bTrue W ∧ A'.v dPOS = BitVec.ofInt W ((2 ^ k - 1 + j0 : ℕ) : ℤ) ∧
        A'.v dVAL = ((L k).getD j0 (0, 0)).2)
    (hN : (∀ j0, j0 < 2 ^ k → ((L k).getD j0 (0, 0)).1 ≠ A00.v dKEY) →
        A'.v dFND = A.v dFND ∧ A'.v dPOS = A.v dPOS ∧ A'.v dVAL = A.v dVAL) :
    dg_Cl A00 L (k + 1) A' := by
  by_cases hex : ∃ j0, j0 < 2 ^ k ∧ ((L k).getD j0 (0, 0)).1 = A00.v dKEY
  · obtain ⟨j0, hj0, hk⟩ := hex
    obtain ⟨f1, f2, f3⟩ := hF j0 hj0 hk
    exact Or.inr ⟨f1, k, j0, by omega, by omega, hk, f3, f2⟩
  · have hn : ∀ j0, j0 < 2 ^ k → ((L k).getD j0 (0, 0)).1 ≠ A00.v dKEY :=
      fun j0 hj0 hk => hex ⟨j0, hj0, hk⟩
    obtain ⟨n1, n2, n3⟩ := hN hn
    have h' := dg_Cl_congr h n1 n3 n2
    rcases h' with ⟨h1, h2, h3⟩ | ⟨h1, i, j, hi, hj, h4, h5, h6⟩
    · refine Or.inl ⟨h1, h2, fun i hi e he' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h3 i hi e he'
      · intro hke
        obtain ⟨j, hj, rfl⟩ := dg_mem_getD he'
        exact hn j (by omega) hke
    · exact Or.inr ⟨h1, i, j, by omega, hj, h4, h5, h6⟩

theorem dg_get_step (I : DI) (hI : I.Good) (A00 : St W) (M : BitVec W → BitVec W) (N : ℕ)
    (L : ℕ → List (BitVec W × BitVec W)) (hL : DInvL I A00 M N L) (hw : Win W (4 * N + 4))
    (k : ℕ) (hk : k < Nat.size N) (A : St W) (hA : dg_OInv A00 N L k A) :
    Runs O (seqs [ .aget dO I.oc dI,
                   .setc dU 0, .sub dU dU dO,
                   .ite dU (seqs [ .aget dB I.pw dI, .sub dB dB dONE, bsearch I ]) .skip,
                   .add dI dI dONE, .add dC dC dONE ]) A (115 * Nat.size N + 200)
      (dg_OInv A00 N L (k + 1)) := by
  obtain ⟨ha, he, hz, hone, hiv, hcv, hcl⟩ := hA
  obtain ⟨hkv, hoc, hpw, hlenL, hsortL, hlkv, hcross, hM, hM0⟩ := hL
  have hW := dg_win_W hw
  have h2k : 2 ^ k ≤ N := Nat.lt_size.mp hk
  have hkN : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring

  have tail : ∀ B : St W, B.a = A00.a → B.e = A00.e → (∀ z, dg_Keep z → B.v z = A00.v z) →
      B.v dONE = BitVec.ofInt W 1 → B.v dI = BitVec.ofInt W (k : ℤ) →
      B.v dC = BitVec.ofInt W ((k : ℤ) - Nat.size N) → dg_Cl A00 L (k + 1) B →
      Runs O (seqs [.add dI dI dONE, .add dC dC dONE]) B (1 + (1 + 0))
        (dg_OInv A00 N L (k + 1)) := by
    intro B hBa hBe hBz hB1 hBi hBc hBcl
    refine Runs.dg_seqs_cons (dg_add dI dI dONE B) (fun B1 e1 => ?_); subst e1
    refine Runs.dg_seqs_cons (dg_add dC dC dONE _) (fun B2 e2 => ?_); subst e2
    refine Runs.dg_seqs_nil ⟨hBa, hBe, fun z hz' => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [St.setv_v]
      rw [if_neg (dg_keep_ne (x := dC) hz' (by decide) (by decide) (by decide)),
        if_neg (dg_keep_ne (x := dI) hz' (by decide) (by decide) (by decide)), hBz z hz']
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact hB1
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hBi, hB1, dg_ofInt_add]; push_cast; ring_nf
    · (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [hBc, hB1, dg_ofInt_add]; push_cast; ring_nf
    · exact dg_Cl_congr hBcl (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte])) (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte])) (by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]))
  refine Runs.mono (c := 30 + (cC 0 + (1 + ((115 * k + 163) + (1 + (1 + 0))))))
    ?_ (by rw [cC_0]; omega) (fun _ h => h)
  refine Runs.dg_seqs_cons (dg_aget dO I.oc dI A k hiv (dg_win_mono hw (by omega)))
    (fun A1 h1 => ?_)
  refine Runs.dg_seqs_cons (dg_setc dU 0 A1) (fun A2 h2 => ?_)
  refine Runs.dg_seqs_cons (dg_sub dU dU dO A2) (fun A3 h3 => ?_)
  have hU3 : A3.v dU = BitVec.ofInt W 0 - A00.a I.oc k := by
    rw [h3, h2, h1]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rw [ha]
  have hz3 : ∀ z, z ≠ dO → z ≠ dU → A3.v z = A.v z := by
    intro z n1 n2; rw [h3, h2, h1]; simp [St.setv_v, n1, n2]
  have ha3 : A3.a = A00.a := by rw [h3, h2, h1]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact ha
  have he3 : A3.e = A00.e := by rw [h3, h2, h1]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact he
  have hzk3 : ∀ z, dg_Keep z → A3.v z = A00.v z := fun z hz' => by
    rw [hz3 z (dg_keep_ne hz' (by decide) (by decide) (by decide))
      (dg_keep_ne hz' (by decide) (by decide) (by decide)), hz z hz']
  have hone3 : A3.v dONE = BitVec.ofInt W 1 := by rw [hz3 dONE (by decide) (by decide), hone]
  have hi3 : A3.v dI = BitVec.ofInt W (k : ℤ) := by rw [hz3 dI (by decide) (by decide), hiv]
  have hc3 : A3.v dC = BitVec.ofInt W ((k : ℤ) - Nat.size N) := by
    rw [hz3 dC (by decide) (by decide), hcv]
  have hcl3 : dg_Cl A00 L k A3 :=
    dg_Cl_congr hcl (hz3 _ (by decide) (by decide)) (hz3 _ (by decide) (by decide))
      (hz3 _ (by decide) (by decide))
  by_cases hb : N.testBit k = true
  · have hU : A3.v dU = bTrue W := by
      rw [hU3, hoc k, if_pos hb, dg_one_eq, dg_ofInt_sub]; rfl
    have hthen : Runs O (seqs [ .aget dB I.pw dI, .sub dB dB dONE, bsearch I ]) A3
        (30 + (1 + ((115 * k + 130) + 0))) (fun B => B.a = A00.a ∧ B.e = A00.e ∧
          (∀ z, dg_Keep z → B.v z = A00.v z) ∧ B.v dONE = BitVec.ofInt W 1 ∧
          B.v dI = BitVec.ofInt W (k : ℤ) ∧ B.v dC = BitVec.ofInt W ((k : ℤ) - Nat.size N) ∧
          dg_Cl A00 L (k + 1) B) := by
      refine Runs.dg_seqs_cons (dg_aget dB I.pw dI A3 k hi3 (dg_win_mono hw (by omega)))
        (fun A4 h4 => ?_)
      refine Runs.dg_seqs_cons (dg_sub dB dB dONE A4) (fun A5 h5 => ?_)
      have hlenk : (L k).length = 2 ^ k := by rw [hlenL k, if_pos hb]
      have ha5 : A5.a = A00.a := by rw [h5, h4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact ha3
      have he5 : A5.e = A00.e := by rw [h5, h4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); exact he3
      have hz5 : ∀ z, z ≠ dB → A5.v z = A3.v z := by
        intro z n1; rw [h5, h4]; simp [St.setv_v, n1]
      have hB5 : A5.v dB = BitVec.ofInt W ((2 ^ k - 1 : ℕ) : ℤ) := by
        rw [h5, h4]; (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte])
        rw [ha3, hpw k (by omega), hone3, dg_ofNat_eq, dg_ofInt_sub]
        congr 1; push_cast [Nat.one_le_two_pow]; ring
      have hkey5 : A5.v dKEY = A00.v dKEY := by
        rw [hz5 dKEY (by decide)]; exact hzk3 dKEY (Or.inr (Or.inl rfl))
      refine Runs.dg_seqs_cons (dg_bsearch I A5 k (L k) (dg_win_mono hw (by omega))
        (by rw [hz5 dI (by decide), hi3]) hB5 (by rw [hz5 dONE (by decide), hone3])
        (fun j hj => by rw [ha5]; exact hpw j (by omega)) hlenk (hsortL k)
        (fun j hj => by rw [ha5]; exact (hlkv k j (by omega)).1)
        (fun j hj => by rw [ha5]; exact (hlkv k j (by omega)).2)) (fun A6 h6 => ?_)
      obtain ⟨ha6, he6, hz6, hF6, hN6⟩ := h6
      rw [hkey5] at hF6 hN6
      refine Runs.dg_seqs_nil ⟨by rw [ha6, ha5], by rw [he6, he5], fun z hz' => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz6 z (dg_keep_nmem_bs z hz'), hz5 z (dg_keep_ne hz' (by decide) (by decide)
          (by decide))]; exact hzk3 z hz'
      · rw [hz6 dONE (by decide), hz5 dONE (by decide), hone3]
      · rw [hz6 dI (by decide), hz5 dI (by decide), hi3]
      · rw [hz6 dC (by decide), hz5 dC (by decide), hc3]
      · refine dg_Cl_level (A := A5) ?_ hlenk hF6 hN6
        exact dg_Cl_congr hcl3 (hz5 _ (by decide)) (hz5 _ (by decide)) (hz5 _ (by decide))
    refine Runs.dg_seqs_cons ((Runs.iteT' (by rw [hU]; exact dg_bTrue_neg (by omega)) hthen).mono
      (by omega) (fun _ h => h)) (fun A9 h9 => tail A9 h9.1 h9.2.1 h9.2.2.1 h9.2.2.2.1
        h9.2.2.2.2.1 h9.2.2.2.2.2.1 h9.2.2.2.2.2.2)
  · have hU : A3.v dU = bFalse W := by
      rw [hU3, hoc k, if_neg hb]; unfold bFalse; simp
    refine Runs.dg_seqs_cons ((Runs.iteF' (by rw [hU]; exact dg_bFalse_nonneg)
      (Runs.skip A3)).mono (by omega) (fun _ h => h)) (fun A9 h9 => ?_)
    subst A9
    have hemp : L k = [] := by
      rw [← List.length_eq_zero_iff, hlenL k, if_neg hb]
    exact tail A3 ha3 he3 hzk3 hone3 hi3 hc3 (dg_Cl_empty hcl3 hemp)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem dg_setv_keep {W : ℕ} {z x : Fin NV} (hz : dg_Keep z) (hx : x.val < 23) (h1 : x ≠ dKEY)
    (h2 : x ≠ dIN) (A : St W) (w : BitVec W) : (A.setv x w).v z = A.v z := by
  rw [St.setv_v, if_neg (dg_keep_ne hz hx h1 h2)]

theorem dget_specX : DGetSpecX := by
  intro W O I hI A M N hD hw
  obtain ⟨L, hL⟩ := hD
  have hL0 := hL
  obtain ⟨hkv, hoc, hpw, hlenL, hsortL, hlkv, hcross, hM, hM0⟩ := hL0
  have hW := dg_win_W hw
  have hKN : Nat.size N ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hwl := dg_win_lt hw
  have hKW : ((Nat.size N : ℕ) : ℤ) < 2 ^ (W - 1) := by
    have : Nat.size N < 2 ^ (W - 1) := by omega
    exact_mod_cast this
  have hkvK : dg_Keep I.kv := Or.inl hI.2
  have hbig : ∀ i, Nat.size N ≤ i → L i = [] := by
    intro i hi
    rw [← List.length_eq_zero_iff, hlenL i, if_neg]
    rw [Nat.testBit_eq_false_of_lt]; · simp
    exact lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hi)
  unfold dget
  refine Runs.mono (c := cC 1 + (cC 0 + (cC 0 + (cC 0 + (cC 0 + (cC 0 + (1 +
    ((Nat.size N * ((115 * Nat.size N + 200) + 5) + 5) + 0)))))))) ?_ ?_ (fun _ h => h)
  rotate_left
  · rw [cC_0, cC_1]; unfold cGet; ring_nf; nlinarith [Nat.zero_le (Nat.size N)]
  refine Runs.dg_seqs_cons (dg_setc dONE 1 A) (fun A1 h1 => ?_); subst h1
  refine Runs.dg_seqs_cons (dg_setc dVAL 0 _) (fun A2 h2 => ?_); subst h2
  refine Runs.dg_seqs_cons (dg_setc dFND 0 _) (fun A3 h3 => ?_); subst h3
  refine Runs.dg_seqs_cons (dg_setc dPOS 0 _) (fun A4 h4 => ?_); subst h4
  refine Runs.dg_seqs_cons (dg_setc dI 0 _) (fun A5 h5 => ?_); subst h5
  refine Runs.dg_seqs_cons (dg_setc dC 0 _) (fun A6 h6 => ?_); subst h6
  refine Runs.dg_seqs_cons (dg_sub dC dC I.kv _) (fun A7 h7 => ?_); subst h7
  have hc : ∀ k (B : St W), k ≤ Nat.size N → dg_OInv A N L k B →
      (B.v dC).toInt = (k : ℤ) - Nat.size N := by
    intro k B hk h
    rw [h.2.2.2.2.2.1]
    apply dg_toInt_ofInt (by omega) <;> omega
  refine Runs.dg_seqs_cons (hloop_count' dC _ (Nat.size N) (115 * Nat.size N + 200) (dg_OInv A N L)
    hc (fun k hk B hB => dg_get_step I hI A M N L hL hw k hk B hB) _ ?_) (fun A8 h8 => ?_)
  · refine ⟨by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]), by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]), fun z hz' => ?_, by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]), by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); simp, ?_, ?_⟩
    · simp (disch := decide) only [dg_setv_keep hz']
    · simp (disch := decide) only [dg_setv_keep hkvK]
      (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte])
      rw [hkv, dg_ofNat_eq, dg_ofInt_sub]; simp
    · refine Or.inl ⟨by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]); rfl, by (simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, ↓reduceIte]), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨ha', he', hz', hone', hi', hc', hcl'⟩ := h8
  have hL2 : DInvL I A8 M N L := by
    unfold DInvL; rw [ha', hz' I.kv hkvK]; exact hL
  refine Runs.dg_seqs_nil ⟨⟨L, hL2⟩, ?_, ⟨fun x hx _ => hz' x (Or.inl hx),
    fun t _ => congrFun ha' t, he', hz' dKEY (Or.inr (Or.inl rfl)),
    hz' dIN (Or.inr (Or.inr rfl))⟩, ?_, ?_⟩
  · rcases hcl' with ⟨f1, f2, f3⟩ | ⟨f1, i, j, hi, hj, f4, f5, f6⟩
    · rw [f2, hM0]
      · simp
      intro i e he
      by_cases hiK : i < Nat.size N
      · exact f3 i hiK e he
      · rw [hbig i (by omega)] at he; simp at he
    · rw [f5, ← f4]; exact (hM i _ (dg_getD_mem hj)).symm
  · intro hneg
    rcases hcl' with ⟨f1, f2, f3⟩ | ⟨f1, i, j, hi, hj, f4, f5, f6⟩
    · rw [f1] at hneg; exact absurd hneg dg_bFalse_nonneg
    · have h2i : 2 ^ i ≤ N := Nat.lt_size.mp hi
      have hj' : j < 2 ^ i := by
        have := hlenL i; split_ifs at this <;> omega
      refine ⟨2 ^ i - 1 + j, by rw [f6, dg_ofNat_eq], by omega, fun v => ?_⟩
      have := dg_update I hI hL2 hj v
      rw [f4] at this; exact this
  · intro hnn
    rcases hcl' with ⟨f1, f2, f3⟩ | ⟨f1, i, j, hi, hj, f4, f5, f6⟩
    · refine ⟨L, hL2, fun i e he => ?_⟩
      by_cases hiK : i < Nat.size N
      · exact f3 i hiK e he
      · rw [hbig i (by omega)] at he; simp at he
    · rw [f1] at hnn; exact absurd (dg_bTrue_neg (by omega)) hnn

theorem dget_spec : DGetSpec := by
  intro W O I hI A M N hD hw
  exact (dget_specX W O I hI A M N hD hw).mono (le_refl _) (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

attribute [local simp] dKEY dIN dVAL dFND dPOS dI dC dC2 dJ dP dQ dR dS dB dT dX dY dLT dD dO dONE
  dU dV

theorem St.seta_a_ne (A : St W) {t s : Fin NA} (k : ℕ) (w : BitVec W) (h : s ≠ t) :
    (A.seta t k w).a s = A.a s := by
  funext l; simp [h]

theorem ds_win_mono {a b : ℕ} (h : Win W a) (hb : b ≤ a) : Win W b := by
  unfold Win at *; omega

theorem ds_win_W {a : ℕ} (h : Win W a) : 1 ≤ W := by
  unfold Win at h
  by_contra hc; push Not at hc; interval_cases W; simp at h

theorem ds_win_int {a : ℕ} (h : Win W a) : (a : ℤ) * 32 + 132 ≤ 2 ^ (W - 1) := by
  unfold Win at h; exact_mod_cast (by omega : a * 32 + 132 ≤ 2 ^ (W - 1))

theorem ds_toInt_ofInt {B : ℕ} (hw : Win W B) {z : ℤ} (h1 : -(B : ℤ) ≤ z) (h2 : z ≤ B) :
    (BitVec.ofInt W z).toInt = z := by
  have hW := ds_win_W hw
  have hb := ds_win_int hw
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem ds_toInt_ofNat {B : ℕ} (hw : Win W B) {k : ℕ} (hk : k ≤ B) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast]; exact ds_toInt_ofInt hw (by omega) (by exact_mod_cast hk)

theorem ds_ofNat_sub {a b : ℕ} (h : b ≤ a) :
    BitVec.ofNat W a - BitVec.ofNat W b = BitVec.ofNat W (a - b) := by
  conv_lhs => rw [show a = (a - b) + b by omega, BitVec.ofNat_add]
  simp

theorem ds_ofNat_add (a b : ℕ) : BitVec.ofNat W a + BitVec.ofNat W b = BitVec.ofNat W (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ds_ofInt_add (a b : ℤ) : BitVec.ofInt W a + BitVec.ofInt W b = BitVec.ofInt W (a + b) :=
  (BitVec.ofInt_add a b).symm

theorem ds_ofInt_sub (a b : ℤ) : BitVec.ofInt W a - BitVec.ofInt W b = BitVec.ofInt W (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← BitVec.ofInt_neg, ds_ofInt_add]

theorem ds_ofNat_int (k : ℕ) : BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) :=
  (BitVec.ofInt_natCast (w := W) k).symm

theorem ds_ofInt_one : BitVec.ofInt W 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, BitVec.ofInt_natCast]; rfl

theorem ds_ofInt_zero : BitVec.ofInt W 0 = 0 := by simp

theorem ds_ofInt_neg (a : ℤ) : -BitVec.ofInt W a = BitVec.ofInt W (-a) := by
  have h := ds_ofInt_sub (W := W) 0 a
  simp only [Int.cast_zero, zero_sub] at h
  rw [← h, ds_ofInt_zero]; simp

theorem ds_nat_of {A : St W} {x : Fin NV} {B k : ℕ} (hw : Win W B) (hk : k ≤ B)
    (h : A.v x = BitVec.ofNat W k) : A.nat x = k := by
  unfold St.nat; rw [h, ds_toInt_ofNat hw hk]; simp

theorem ds_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St W) {B k : ℕ} (hw : Win W B)
    (hk : k ≤ B) (hi : A.v i = BitVec.ofNat W k) :
    Runs O (.aget x t i) A 30 (· = A.setv x (A.a t k)) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi, ds_toInt_ofNat hw hk]; omega
  have hn := ds_nat_of hw hk hi
  have E := HExec.aget (O := O) x t i A h0 (by rw [hn]; exact ds_win_mono hw hk)
  rw [hn] at E
  exact (Runs.prim E).mono (cA_le t) (fun _ h => h)

theorem ds_aset (t : Fin NA) (i y : Fin NV) (A : St W) {B k : ℕ} (hw : Win W B)
    (hk : k ≤ B) (hi : A.v i = BitVec.ofNat W k) :
    Runs O (.aset t i y) A 30 (· = A.seta t k (A.v y)) := by
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi, ds_toInt_ofNat hw hk]; omega
  have hn := ds_nat_of hw hk hi
  have E := HExec.aset (O := O) t i y A h0 (by rw [hn]; exact ds_win_mono hw hk)
  rw [hn] at E
  exact (Runs.prim E).mono (cA_le t) (fun _ h => h)

theorem ds_setc (x : Fin NV) (c : ℤ) (A : St W) :
    Runs O (.setc x c) A (cC c) (· = A.setv x (BitVec.ofInt W c)) := Runs.prim (HExec.setc x c A)
theorem ds_add (x y z : Fin NV) (A : St W) :
    Runs O (.add x y z) A 1 (· = A.setv x (A.v y + A.v z)) := Runs.prim (HExec.add x y z A)
theorem ds_sub (x y z : Fin NV) (A : St W) :
    Runs O (.sub x y z) A 1 (· = A.setv x (A.v y - A.v z)) := Runs.prim (HExec.sub x y z A)
theorem ds_mov (x y : Fin NV) (A : St W) :
    Runs O (.mov x y) A 2 (· = A.setv x (A.v y)) := Runs.prim (HExec.mov x y A)

theorem Runs.then {s1 s2 : HS} {A A1 : St W} {c1 c2 : ℕ} {P : St W → Prop}
    (h1 : Runs O s1 A c1 (· = A1)) (h2 : Runs O s2 A1 c2 P) : Runs O (.seq s1 s2) A (c1 + c2) P :=
  h1.seq (fun _ e => by rw [e]; exact h2)

theorem Runs.seqs_nil' (A : St W) : Runs O (seqs []) A 0 (· = A) := Runs.prim (HExec.seqs_nil A)

theorem Runs.seqs_cons' {s : HS} {r : List HS} {A : St W} {c1 c2 : ℕ} {P1 P : St W → Prop}
    (h1 : Runs O s A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (c1 + c2) P := Runs.seq h1 h2

theorem Runs.seqs_one {s : HS} {A : St W} {c : ℕ} {P : St W → Prop} (h : Runs O s A c P) :
    Runs O (seqs [s]) A c P := by
  have := h.seq (fun A1 p => (Runs.seqs_nil' A1).mono le_rfl (fun _ e => e ▸ p))
  simpa [seqs] using this

def ds_wv : HS → List (Fin NV)
  | .skip => [] | .setc x _ => [x] | .mov x _ => [x] | .add x _ _ => [x] | .sub x _ _ => [x]
  | .mul x _ _ => [x] | .aget x _ _ => [x] | .aset _ _ _ => [] | .eget x _ => [x]
  | .eset _ _ => [] | .flow _ _ => []
  | .seq a b => ds_wv a ++ ds_wv b | .ite _ a b => ds_wv a ++ ds_wv b | .loop _ b => ds_wv b

def ds_wa : HS → List (Fin NA)
  | .aset t _ _ => [t]
  | .seq a b => ds_wa a ++ ds_wa b | .ite _ a b => ds_wa a ++ ds_wa b | .loop _ b => ds_wa b
  | _ => []

def ds_we : HS → Bool
  | .eset _ _ => true | .flow _ _ => true
  | .seq a b => ds_we a || ds_we b | .ite _ a b => ds_we a || ds_we b | .loop _ b => ds_we b
  | _ => false

theorem ds_frame {s : HS} {A A' : St W} {t : ℕ} {tr : List IntegerQuery}
    (h : HExec O s A t tr A') :
    (∀ y, y ∉ ds_wv s → A'.v y = A.v y) ∧ (∀ u, u ∉ ds_wa s → A'.a u = A.a u) ∧
      (ds_we s = false → A'.e = A.e) := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | setc x c A | mov x _ A | add x _ _ A | sub x _ _ A | mul x _ _ A =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [ds_wv, List.mem_singleton] at hy; simp [hy]
  | aget x t i A _ _ =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [ds_wv, List.mem_singleton] at hy; simp [hy]
  | eget x p A _ =>
    refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ => rfl⟩
    simp only [ds_wv, List.mem_singleton] at hy; simp [hy]
  | aset t i y A _ _ =>
    refine ⟨fun _ _ => rfl, fun u hu => ?_, fun _ => rfl⟩
    simp only [ds_wa, List.mem_singleton] at hu
    funext l; simp [hu]
  | eset p y A _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => by simp [ds_we] at h⟩
  | flow q r A _ _ _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => by simp [ds_we] at h⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · simp only [ds_wv, List.mem_append, not_or] at hy
      rw [ihb.1 y hy.2, iha.1 y hy.1]
    · simp only [ds_wa, List.mem_append, not_or] at hu
      rw [ihb.2.1 u hu.2, iha.2.1 u hu.1]
    · simp only [ds_we, Bool.or_eq_false_iff] at he
      rw [ihb.2.2 he.2, iha.2.2 he.1]
  | iteT c a b A A' t tr _ _ ih =>
    refine ⟨fun y hy => ih.1 y (by simp only [ds_wv, List.mem_append, not_or] at hy; exact hy.1),
      fun u hu => ih.2.1 u (by simp only [ds_wa, List.mem_append, not_or] at hu; exact hu.1),
      fun he => ih.2.2 (by simp only [ds_we, Bool.or_eq_false_iff] at he; exact he.1)⟩
  | iteF c a b A A' t tr _ _ ih =>
    refine ⟨fun y hy => ih.1 y (by simp only [ds_wv, List.mem_append, not_or] at hy; exact hy.2),
      fun u hu => ih.2.1 u (by simp only [ds_wa, List.mem_append, not_or] at hu; exact hu.2),
      fun he => ih.2.2 (by simp only [ds_we, Bool.or_eq_false_iff] at he; exact he.2)⟩
  | loopF => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 _ _ _ ihb ihr =>
    refine ⟨fun y hy => ?_, fun u hu => ?_, fun he => ?_⟩
    · have hy' : y ∉ ds_wv body := by simpa [ds_wv] using hy
      rw [ihr.1 y hy, ihb.1 y hy']
    · have hu' : u ∉ ds_wa body := by simpa [ds_wa] using hu
      rw [ihr.2.1 u hu, ihb.2.1 u hu']
    · have he' : ds_we body = false := by simpa [ds_we] using he
      rw [ihr.2.2 he, ihb.2.2 he']

theorem Runs.frame {s : HS} {A : St W} {c : ℕ} {P : St W → Prop} (h : Runs O s A c P) :
    Runs O s A c (fun A' => P A' ∧ (∀ y, y ∉ ds_wv s → A'.v y = A.v y) ∧
      (∀ u, u ∉ ds_wa s → A'.a u = A.a u) ∧ (ds_we s = false → A'.e = A.e)) := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t, A', E, ⟨p, ds_frame E⟩, ht⟩

theorem ds_loop_gen (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → St W → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → ((A.v c).toInt < 0 ↔ k < N))
    (hstep : ∀ k, k < N → ∀ A, Inv k A → Runs O body A (cost k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → Runs O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      Runs O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, HExec.loopF _ _ _ ?_, h, by simp⟩
    rw [hc k A le_rfl h]; omega
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1, ht1⟩ := hstep k hlt A h
    obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, A2, ?_, p2, ?_⟩
    · have := HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] ((hc k A hlt.le h).2 hlt) E1 E2
      simpa using this
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

def ds_nu (N : ℕ) : ℕ := padicValNat 2 (N + 1)

theorem ds_nu_facts (N : ℕ) :
    (∀ i < ds_nu N, N.testBit i = true) ∧ N.testBit (ds_nu N) = false ∧
    ∀ i, (N + 1).testBit i = if i < ds_nu N then false else if i = ds_nu N then true
      else N.testBit i := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.even_or_odd N with ⟨M, hM⟩ | ⟨M, hM⟩
    ·
      have hnu : ds_nu N = 0 := by
        unfold ds_nu; apply padicValNat.eq_zero_of_not_dvd; omega
      rw [hnu]
      refine ⟨fun i hi => absurd hi (by omega), ?_, fun i => ?_⟩
      · rw [Nat.testBit_zero]; simp; omega
      · rcases i with _ | i
        · simp [Nat.testBit_zero]; omega
        · simp only [Nat.not_lt_zero, if_false, Nat.succ_ne_zero, if_false]
          rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega
    ·
      have hlt : M < N := by omega
      obtain ⟨h1, h2, h3⟩ := ih M hlt
      have hnu : ds_nu N = ds_nu M + 1 := by
        unfold ds_nu
        rw [show N + 1 = 2 * (M + 1) by omega, padicValNat.mul (by norm_num) (by omega),
          padicValNat_self]; ring
      rw [hnu]
      have hd : N / 2 = M := by omega
      have hd' : (N + 1) / 2 = M + 1 := by omega
      refine ⟨fun i hi => ?_, ?_, fun i => ?_⟩
      · rcases i with _ | i
        · simp [Nat.testBit_zero]; omega
        · rw [Nat.testBit_succ, hd]; exact h1 i (by omega)
      · rw [Nat.testBit_succ, hd]; exact h2
      · rcases i with _ | i
        · simp [Nat.testBit_zero]; omega
        · rw [Nat.testBit_succ, Nat.testBit_succ, hd, hd', h3 i]
          by_cases a : i < ds_nu M
          · simp [a]
          · by_cases b : i = ds_nu M
            · subst b; simp
            · simp [a, b]

theorem ds_nu_le_size (N : ℕ) : ds_nu N ≤ Nat.size N := by
  by_contra h; push Not at h
  have := (ds_nu_facts N).1 (Nat.size N) h
  rw [Nat.testBit_eq_false_of_lt (Nat.lt_size_self N)] at this
  exact Bool.false_ne_true this

theorem ds_pow_nu_dvd (N : ℕ) : 2 ^ ds_nu N ∣ N + 1 := pow_padicValNat_dvd

theorem ds_pow_nu_le (N : ℕ) : 2 ^ ds_nu N ≤ N + 1 := Nat.le_of_dvd (by omega) (ds_pow_nu_dvd N)

theorem ds_size_succ (N : ℕ) :
    Nat.size (N + 1) = if ds_nu N = Nat.size N then ds_nu N + 1 else Nat.size N := by
  have hlt := Nat.lt_size_self N
  split_ifs with h
  · have hd := ds_pow_nu_dvd N
    rw [h] at hd
    have heq : N + 1 = 2 ^ Nat.size N := by
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [heq, Nat.size_pow, h]
  · apply le_antisymm
    · rw [Nat.size_le]
      have hne : N + 1 ≠ 2 ^ Nat.size N := by
        intro he
        apply h
        unfold ds_nu
        rw [he, padicValNat.prime_pow]
      omega
    · exact Nat.size_le_size (by omega)

theorem ds_size_le_self (N : ℕ) : Nat.size N ≤ N := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem ds_isum_succ (N : ℕ) : isum (N + 1) = isum N + 2 ^ ds_nu N := by
  unfold isum ds_nu; rw [Finset.sum_range_succ]

theorem ds_isum_double (M : ℕ) : isum (2 * M) = M + 2 * isum M := by
  induction M with
  | zero => simp [isum]
  | succ M ih =>
    rw [show 2 * (M + 1) = (2 * M + 1) + 1 by ring, ds_isum_succ, ds_isum_succ, ih,
      ds_isum_succ M]
    have h1 : ds_nu (2 * M) = 0 := by
      unfold ds_nu; apply padicValNat.eq_zero_of_not_dvd; omega
    have h2 : ds_nu (2 * M + 1) = ds_nu M + 1 := by
      unfold ds_nu
      rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, padicValNat.mul (by norm_num) (by omega),
        padicValNat_self]; ring
    rw [h1, h2, pow_succ]; ring

theorem isum_le (N : ℕ) : isum N ≤ N * (Nat.size N + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [isum]
      · have h := ih M (by omega)
        rw [ds_isum_double]
        have hs : Nat.size (2 * M) = Nat.size M + 1 := by
          rw [show 2 * M = Nat.bit false M by simp [Nat.bit]]
          exact Nat.size_bit (by simp [Nat.bit]; omega)
        rw [hs]; nlinarith
    · have h := ih M (by omega)
      rw [ds_isum_succ, ds_isum_double]
      have h1 : ds_nu (2 * M) = 0 := by
        unfold ds_nu; apply padicValNat.eq_zero_of_not_dvd; omega
      have hs : Nat.size (2 * M + 1) = Nat.size M + 1 := by
        rw [show 2 * M + 1 = Nat.bit true M by simp [Nat.bit]]
        exact Nat.size_bit (by simp [Nat.bit])
      rw [h1, hs]; nlinarith

structure DSGood (I : DI) : Prop where
  lk_lv : I.lk ≠ I.lv
  lk_oc : I.lk ≠ I.oc
  lk_pw : I.lk ≠ I.pw
  lk_bk : I.lk ≠ I.bk
  lk_bv : I.lk ≠ I.bv
  lk_ck : I.lk ≠ I.ck
  lk_cv : I.lk ≠ I.cv
  lv_oc : I.lv ≠ I.oc
  lv_pw : I.lv ≠ I.pw
  lv_bk : I.lv ≠ I.bk
  lv_bv : I.lv ≠ I.bv
  lv_ck : I.lv ≠ I.ck
  lv_cv : I.lv ≠ I.cv
  oc_pw : I.oc ≠ I.pw
  oc_bk : I.oc ≠ I.bk
  oc_bv : I.oc ≠ I.bv
  oc_ck : I.oc ≠ I.ck
  oc_cv : I.oc ≠ I.cv
  pw_bk : I.pw ≠ I.bk
  pw_bv : I.pw ≠ I.bv
  pw_ck : I.pw ≠ I.ck
  pw_cv : I.pw ≠ I.cv
  bk_bv : I.bk ≠ I.bv
  bk_ck : I.bk ≠ I.ck
  bk_cv : I.bk ≠ I.cv
  bv_ck : I.bv ≠ I.ck
  bv_cv : I.bv ≠ I.cv
  ck_cv : I.ck ≠ I.cv
  kv : 23 ≤ I.kv.val

theorem ds_good {I : DI} (hI : I.Good) : DSGood I := by
  obtain ⟨hn, hk⟩ := hI
  simp only [DI.arrs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  constructor <;> first | exact hk | tauto

theorem ds_kv_ne {I : DI} (g : DSGood I) (x : Fin NV) (hx : x.val < 23) : x ≠ I.kv := by
  intro e; have := g.kv; rw [← e] at this; omega

theorem ds_kv_f {I : DI} (g : DSGood I) (x : Fin NV) (hx : x.val < 23) : (x = I.kv) = False :=
  eq_false (ds_kv_ne g x hx)
theorem ds_kv_f' {I : DI} (g : DSGood I) (x : Fin NV) (hx : x.val < 23) : (I.kv = x) = False :=
  eq_false (Ne.symm (ds_kv_ne g x hx))

theorem dreset_spec : DResetSpec := by
  intro W O I hI A K0 hK hocc hw
  have g := ds_good hI
  have hW := ds_win_W hw
  have kf := ds_kv_f g
  have kf' := ds_kv_f' g
  have k5 : (5 : Fin NV) ≠ I.kv := ds_kv_ne g 5 (by decide)
  have k6 : (6 : Fin NV) ≠ I.kv := ds_kv_ne g 6 (by decide)
  have k19 : (19 : Fin NV) ≠ I.kv := ds_kv_ne g 19 (by decide)
  have k20 : (20 : Fin NV) ≠ I.kv := ds_kv_ne g 20 (by decide)

  let Inv : ℕ → St W → Prop := fun k B =>
    B.v dONE = BitVec.ofInt W 1 ∧ B.v dI = BitVec.ofNat W k ∧
    B.v dC = BitVec.ofInt W ((k : ℤ) - K0) ∧ B.v dO = BitVec.ofInt W 0 ∧
    (∀ i, B.a I.oc i = if i < k then 0 else A.a I.oc i) ∧
    (∀ u, u ≠ I.oc → B.a u = A.a u) ∧ B.e = A.e ∧
    (∀ y : Fin NV, y ≠ dONE → y ≠ dI → y ≠ dC → y ≠ dO → B.v y = A.v y)
  have hloop : ∀ B, Inv 0 B → Runs O (.loop dC (seqs [ .aset I.oc dI dO, .add dI dI dONE,
      .add dC dC dONE ])) B ((∑ k ∈ Finset.range K0, (40 + 5)) + 5) (Inv K0) := by
    refine ds_loop_gen (O := O) dC _ K0 (fun _ => 40) Inv ?_ ?_
    · intro k B hk hB
      rw [hB.2.2.1, ds_toInt_ofInt (B := K0 + 4) hw (by omega) (by omega)]; omega
    · intro k hk B hB
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
      refine (Runs.seqs_cons' (ds_aset I.oc dI dO B hw (by omega : k ≤ K0 + 4) b2) fun B1 e1 =>
        Runs.seqs_cons' (ds_add dI dI dONE B1) fun B2 e2 =>
        Runs.seqs_cons' (ds_add dC dC dONE B2) fun B3 e3 =>
          (Runs.seqs_nil' B3).mono (le_refl 0) (fun A' (e : A' = B3) => ?_)).mono (by norm_num)
          (fun _ h => h)
      subst e e3 e2 e1
      simp only [dONE, dI, dC, dO] at b1 b2 b3 b4 b8
      refine ⟨by simp [b1], ?_, ?_, by simp [b4], fun i => ?_, fun u hu => ?_, by simp [b7],
        fun y h1 h2 h3 h4 => by simp at h1 h2 h3 h4; simp [h1, h2, h3, b8 y h1 h2 h3 h4]⟩
      · simp [b2, b1]; simp only [ds_ofNat_int, ds_ofInt_add]; congr 1
      · simp [b3, b1]; simp only [ds_ofNat_int, ds_ofInt_add]; congr 1; push_cast; ring
      · simp only [St.seta_a, St.setv_a]
        by_cases hi : i = k
        · subst hi; simp [b4]
        · simp only [hi, and_false, if_false, b5]
          by_cases h' : i < k
          · simp [h', show i < k + 1 by omega]
          · simp [h', show ¬ i < k + 1 by omega]
      · simp only [St.setv_a]; rw [St.seta_a_ne _ _ _ hu]; exact b6 u hu
  unfold dreset
  refine (Runs.seqs_cons' (O := O) (ds_setc dONE 1 A) fun B1 e1 =>
    Runs.seqs_cons' (ds_setc dI 0 B1) fun B2 e2 =>
    Runs.seqs_cons' (ds_setc dC 0 B2) fun B3 e3 =>
    Runs.seqs_cons' (ds_sub dC dC I.kv B3) fun B4 e4 =>
    Runs.seqs_cons' (ds_setc dO 0 B4) fun B5 e5 =>
    Runs.seqs_cons' (hloop B5 ?_) fun B6 hB6 =>
    Runs.seqs_cons' (ds_setc I.kv 0 B6) fun B7 e7 =>
    Runs.seqs_cons' (ds_setc dI 0 B7) fun B8 e8 =>
    Runs.seqs_cons' (ds_aset I.pw dI dONE B8 hw (by omega : 0 ≤ K0 + 4) (by
        subst e8; simp)) fun B9 e9 =>
      (Runs.seqs_nil' B9).mono (le_refl 0) (fun A' (e : A' = B9) => ?_)).mono ?_ (fun _ h => h)
  ·
    subst e5 e4 e3 e2 e1
    refine ⟨by simp, by simp, ?_, by simp, fun i => by simp, fun u _ => by simp, by simp,
      fun y h1 h2 h3 h4 => by simp at h1 h2 h3 h4; simp [h1, h2, h3, h4]⟩
    simp [k6.symm, k5.symm, k20.symm, hK]
    rw [ds_ofNat_int, ds_ofInt_neg]
  ·
    subst e e9 e8 e7
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB6
    simp only [dONE, dI, dC, dO] at b1 b2 b3 b4 b8
    refine ⟨⟨fun _ => [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [k5, k6, k19, k20, k5.symm, k6.symm, k19.symm, k20.symm]
    · intro i
      rw [St.seta_a_ne _ _ _ g.oc_pw]
      simp only [St.setv_a, b5, Nat.zero_testBit, Bool.false_eq_true, if_false]
      split_ifs with h
      · rfl
      · exact hocc i (by omega)
    · intro i hi
      simp only [Nat.size_zero, Nat.le_zero] at hi; subst hi
      simp [b1, k5, k6, k19, k20, k5.symm, k6.symm, k19.symm, k20.symm]
    · intro i; simp
    · intro i; simp
    · intro i j hj; simp at hj
    · intro i i' e e' he; simp at he
    · intro i e he; simp at he
    · intro k _; rfl
    · intro x hx hxk
      have n1 : x ≠ 20 := fun h => by rw [h] at hx; exact absurd hx (by decide)
      have n2 : x ≠ 5 := fun h => by rw [h] at hx; exact absurd hx (by decide)
      have n3 : x ≠ 6 := fun h => by rw [h] at hx; exact absurd hx (by decide)
      have n4 : x ≠ 19 := fun h => by rw [h] at hx; exact absurd hx (by decide)
      simp [hxk, n2, b8 x n1 n2 n3 n4]
    · intro u hu
      have h1 : u ≠ I.pw := fun h => hu (by simp [DI.arrs, h])
      have h2 : u ≠ I.oc := fun h => hu (by simp [DI.arrs, h])
      rw [St.seta_a_ne _ _ _ h1]; simp [b6 u h2]
    · simp [b7]
    · have k0 : (0 : Fin NV) ≠ I.kv := ds_kv_ne g 0 (by decide)
      simp [b8 0 (by decide) (by decide) (by decide) (by decide), k0, k0.symm]
    · have k1 : (1 : Fin NV) ≠ I.kv := ds_kv_ne g 1 (by decide)
      simp [b8 1 (by decide) (by decide) (by decide) (by decide), k1, k1.symm]
  · simp only [cC_1, cC_0, cRes, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem ds_one' : (1 : BitVec W) = BitVec.ofInt W 1 := ds_ofInt_one.symm

theorem ds_agetI (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St W) {Bd k : ℕ} (hw : Win W Bd)
    (hk : k ≤ Bd) (hi : A.v i = BitVec.ofInt W (k : ℤ)) :
    Runs O (.aget x t i) A 30 (· = A.setv x (A.a t k)) :=
  ds_aget x t i A hw hk (by rw [hi, ds_ofNat_int])

theorem ds_asetI (t : Fin NA) (i y : Fin NV) (A : St W) {Bd k : ℕ} (hw : Win W Bd)
    (hk : k ≤ Bd) (hi : A.v i = BitVec.ofInt W (k : ℤ)) :
    Runs O (.aset t i y) A 30 (· = A.seta t k (A.v y)) :=
  ds_aset t i y A hw hk (by rw [hi, ds_ofNat_int])

theorem ds_neg_iff {Bd : ℕ} (hw : Win W Bd) {z : ℤ} (h1 : -(Bd : ℤ) ≤ z) (h2 : z ≤ Bd) :
    (BitVec.ofInt W z).toInt < 0 ↔ z < 0 := by
  rw [ds_toInt_ofInt hw h1 h2]

theorem ds_oi {a b : ℤ} (h : a = b) : BitVec.ofInt W a = BitVec.ofInt W b := h ▸ rfl


set_option hygiene false

set_option hygiene true

theorem ds_takeL {I : DI} (g : DSGood I) (B : St W) {Bd m p r : ℕ} (hw : Win W Bd)
    (h1 : m + p ≤ Bd) (h2 : r ≤ Bd)
    (hB : B.v dB = BitVec.ofInt W (m : ℤ)) (hP : B.v dP = BitVec.ofInt W (p : ℤ))
    (hR : B.v dR = BitVec.ofInt W (r : ℤ)) (hO : B.v dONE = BitVec.ofInt W 1) :
    Runs O (takeL I) B 125 (fun B' =>
      (∀ j, B'.a I.ck j = if j = r then B.a I.lk (m + p) else B.a I.ck j) ∧
      (∀ j, B'.a I.cv j = if j = r then B.a I.lv (m + p) else B.a I.cv j) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → B'.a u = B.a u) ∧
      B'.v dP = BitVec.ofInt W ((p + 1 : ℕ) : ℤ) ∧
      (∀ y, y ≠ dT → y ≠ dU → y ≠ dP → B'.v y = B.v y) ∧ B'.e = B.e) := by
  unfold takeL
  refine (Runs.seqs_cons' (ds_add dT dB dP B) fun B1 e1 =>
    Runs.seqs_cons' (ds_agetI dU I.lk dT B1 hw h1 (by subst e1; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hB, hP]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun B2 e2 =>
    Runs.seqs_cons' (ds_asetI I.ck dR dU B2 hw h2 (by subst e1 e2; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR])) fun B3 e3 =>
    Runs.seqs_cons' (ds_agetI dU I.lv dT B3 hw h1 (by subst e1 e2 e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hB, hP]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))))
      fun B4 e4 =>
    Runs.seqs_cons' (ds_asetI I.cv dR dU B4 hw h2 (by subst e1 e2 e3 e4; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR])) fun B5 e5 =>
    Runs.seqs_cons' (ds_add dP dP dONE B5) fun B6 e6 =>
      (Runs.seqs_nil' B6).mono (le_refl 0) (fun A' (e : A' = B6) => ?_)).mono (by norm_num)
      (fun _ h => h)
  subst e e6 e5 e4 e3 e2 e1
  have hT : B.v dB + B.v dP = BitVec.ofNat W (m + p) := by rw [hB, hP]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  refine ⟨fun j => ?_, fun j => ?_, fun u h1 h2 => ?_, ?_, fun y h1 h2 h3 => ?_, ?_⟩
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hT]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hT]
  · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hP, hO]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2, h3]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]

theorem ds_takeB {I : DI} (g : DSGood I) (B : St W) {Bd q r : ℕ} (hw : Win W Bd)
    (h1 : q ≤ Bd) (h2 : r ≤ Bd)
    (hQ : B.v dQ = BitVec.ofInt W (q : ℤ))
    (hR : B.v dR = BitVec.ofInt W (r : ℤ)) (hO : B.v dONE = BitVec.ofInt W 1) :
    Runs O (takeB I) B 125 (fun B' =>
      (∀ j, B'.a I.ck j = if j = r then B.a I.bk q else B.a I.ck j) ∧
      (∀ j, B'.a I.cv j = if j = r then B.a I.bv q else B.a I.cv j) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → B'.a u = B.a u) ∧
      B'.v dQ = BitVec.ofInt W ((q + 1 : ℕ) : ℤ) ∧
      (∀ y, y ≠ dU → y ≠ dQ → B'.v y = B.v y) ∧ B'.e = B.e) := by
  unfold takeB
  refine (Runs.seqs_cons' (ds_agetI dU I.bk dQ B hw h1 hQ) fun B2 e2 =>
    Runs.seqs_cons' (ds_asetI I.ck dR dU B2 hw h2 (by subst e2; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR])) fun B3 e3 =>
    Runs.seqs_cons' (ds_agetI dU I.bv dQ B3 hw h1 (by subst e2 e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hQ]))
      fun B4 e4 =>
    Runs.seqs_cons' (ds_asetI I.cv dR dU B4 hw h2 (by subst e2 e3 e4; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR])) fun B5 e5 =>
    Runs.seqs_cons' (ds_add dQ dQ dONE B5) fun B6 e6 =>
      (Runs.seqs_nil' B6).mono (le_refl 0) (fun A' (e : A' = B6) => ?_)).mono (by norm_num)
      (fun _ h => h)
  subst e e6 e5 e4 e3 e2
  refine ⟨fun j => ?_, fun j => ?_, fun u h1 h2 => ?_, ?_, fun y h1 h2 => ?_, ?_⟩
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hQ]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hQ]
  · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hQ, hO]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]

abbrev DE (W : ℕ) := BitVec W × BitVec W

def dle (W : ℕ) (a b : DE W) : Bool := decide (a.1.toInt ≤ b.1.toInt)

theorem ds_drop_cons {α : Type} {l t : List α} {r : ℕ} {x d : α} (h : l.drop r = x :: t) :
    l.getD r d = x ∧ l.drop (r + 1) = t := by
  constructor
  · have := congrArg (fun l => l.getD 0 d) h
    simpa [List.getD_eq_getElem?_getD] using this
  · rw [← List.drop_drop, h]; rfl

theorem ds_drop_getD {α : Type} (l : List α) {p : ℕ} (d : α) (hp : p < l.length) :
    l.drop p = l.getD p d :: l.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  rfl

def ds_MInv (I : DI) (A : St W) (Lk Bk : List (DE W)) (m r ρ : ℕ) (B : St W) : Prop :=
  ∃ p q : ℕ, p + q = r ∧ p ≤ m + 1 ∧ q ≤ m + 1 ∧
    B.v dP = BitVec.ofInt W (p : ℤ) ∧ B.v dQ = BitVec.ofInt W (q : ℤ) ∧
    B.v dR = BitVec.ofInt W (ρ : ℤ) ∧ B.v dC2 = BitVec.ofInt W ((ρ : ℤ) - 2 * ((m + 1 : ℕ) : ℤ)) ∧
    B.v dS = BitVec.ofInt W ((m + 1 : ℕ) : ℤ) ∧ B.v dB = BitVec.ofInt W (m : ℤ) ∧
    B.v dONE = BitVec.ofInt W 1 ∧
    (Lk.drop p).merge (Bk.drop q) (dle W) = (Lk.merge Bk (dle W)).drop r ∧
    (∀ j < r, B.a I.ck j = ((Lk.merge Bk (dle W)).getD j (0, 0)).1 ∧
      B.a I.cv j = ((Lk.merge Bk (dle W)).getD j (0, 0)).2) ∧
    (∀ u, u ≠ I.ck → u ≠ I.cv → B.a u = A.a u) ∧ B.e = A.e

def ds_mprog (I : DI) : HS :=
  seqs [ .sub dX dP dS, .sub dY dQ dS,
    .ite dX
      (.ite dY
        (seqs [ .add dT dB dP, .aget dU I.lk dT, .aget dV I.bk dQ, ltS dV dU dLT dD,
                .ite dLT (takeB I) (takeL I) ])
        (takeL I))
      (takeB I),
    .add dR dR dONE, .add dC2 dC2 dONE ]

theorem ds_dmerge_eq (I : DI) : dmerge I = seqs [ .aget dS I.pw dI, .sub dB dS dONE,
    .setc dP 0, .setc dQ 0, .setc dR 0, .setc dC2 0, .sub dC2 dC2 dS, .sub dC2 dC2 dS,
    .loop dC2 (ds_mprog I) ] := rfl

theorem ds_mbody {I : DI} (g : DSGood I) (A : St W) (Lk Bk : List (DE W)) {Bd m : ℕ}
    (hw : Win W Bd) (hBd : 2 * m + 2 ≤ Bd) (hLlen : Lk.length = m + 1) (hBlen : Bk.length = m + 1)
    (hLa : ∀ j < m + 1, A.a I.lk (m + j) = (Lk.getD j (0, 0)).1 ∧
      A.a I.lv (m + j) = (Lk.getD j (0, 0)).2)
    (hBa : ∀ j < m + 1, A.a I.bk j = (Bk.getD j (0, 0)).1 ∧ A.a I.bv j = (Bk.getD j (0, 0)).2)
    (r : ℕ) (hr : r < 2 * (m + 1)) (B : St W) (hB : ds_MInv I A Lk Bk m r r B) :
    Runs O (ds_mprog I) B 245 (ds_MInv I A Lk Bk m (r + 1) (r + 1)) := by
  have hW := ds_win_W hw
  obtain ⟨p, q, hpq, hp, hq, hP, hQ, hR, hC, hS, hBv, hO, hmer, hck, harr, he⟩ := hB
  set d : DE W := (0, 0)
  set Mg := Lk.merge Bk (dle W)
  have finL : ∀ Bx B' : St W, p < m + 1 →
      (Lk.drop p).merge (Bk.drop q) (dle W) =
        Lk.getD p d :: (Lk.drop (p + 1)).merge (Bk.drop q) (dle W) →
      Bx.v dQ = B.v dQ → Bx.v dR = B.v dR → Bx.v dC2 = B.v dC2 → Bx.v dS = B.v dS →
      Bx.v dB = B.v dB → Bx.v dONE = B.v dONE → Bx.a = B.a → Bx.e = B.e →
      ((∀ j, B'.a I.ck j = if j = r then Bx.a I.lk (m + p) else Bx.a I.ck j) ∧
      (∀ j, B'.a I.cv j = if j = r then Bx.a I.lv (m + p) else Bx.a I.cv j) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → B'.a u = Bx.a u) ∧
      B'.v dP = BitVec.ofInt W ((p + 1 : ℕ) : ℤ) ∧
      (∀ y, y ≠ dT → y ≠ dU → y ≠ dP → B'.v y = Bx.v y) ∧ B'.e = Bx.e) →
      ds_MInv I A Lk Bk m (r + 1) r B' := by
    intro Bx B' hp1 hfirst xQ xR xC xS xB xO xa xe ⟨c1, c2, c3, c4, c5, c6⟩
    have hd := ds_drop_cons (d := d) (hmer.symm.trans hfirst)
    have hl := hLa p hp1
    refine ⟨p + 1, q, by omega, hp1, hq, c4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c5 dQ (by decide) (by decide) (by decide), xQ, hQ]
    · rw [c5 dR (by decide) (by decide) (by decide), xR, hR]
    · rw [c5 dC2 (by decide) (by decide) (by decide), xC, hC]
    · rw [c5 dS (by decide) (by decide) (by decide), xS, hS]
    · rw [c5 dB (by decide) (by decide) (by decide), xB, hBv]
    · rw [c5 dONE (by decide) (by decide) (by decide), xO, hO]
    · rw [← hd.2]
    · intro j hj
      rw [c1 j, c2 j]
      by_cases hjr : j = r
      · subst hjr; simp only [if_true]
        rw [xa, harr I.lk g.lk_ck g.lk_cv, harr I.lv g.lv_ck g.lv_cv, hl.1, hl.2, hd.1]
        exact ⟨rfl, rfl⟩
      · simp only [hjr, if_false]; rw [xa]; exact hck j (by omega)
    · intro u h1 h2; rw [c3 u h1 h2, xa, harr u h1 h2]
    · rw [c6, xe, he]
  have finB : ∀ Bx B' : St W, q < m + 1 →
      (Lk.drop p).merge (Bk.drop q) (dle W) =
        Bk.getD q d :: (Lk.drop p).merge (Bk.drop (q + 1)) (dle W) →
      Bx.v dP = B.v dP → Bx.v dR = B.v dR → Bx.v dC2 = B.v dC2 → Bx.v dS = B.v dS →
      Bx.v dB = B.v dB → Bx.v dONE = B.v dONE → Bx.a = B.a → Bx.e = B.e →
      ((∀ j, B'.a I.ck j = if j = r then Bx.a I.bk q else Bx.a I.ck j) ∧
      (∀ j, B'.a I.cv j = if j = r then Bx.a I.bv q else Bx.a I.cv j) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → B'.a u = Bx.a u) ∧
      B'.v dQ = BitVec.ofInt W ((q + 1 : ℕ) : ℤ) ∧
      (∀ y, y ≠ dU → y ≠ dQ → B'.v y = Bx.v y) ∧ B'.e = Bx.e) →
      ds_MInv I A Lk Bk m (r + 1) r B' := by
    intro Bx B' hq1 hfirst xP xR xC xS xB xO xa xe ⟨c1, c2, c3, c4, c5, c6⟩
    have hd := ds_drop_cons (d := d) (hmer.symm.trans hfirst)
    have hl := hBa q hq1
    refine ⟨p, q + 1, by omega, hp, hq1, ?_, c4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c5 dP (by decide) (by decide), xP, hP]
    · rw [c5 dR (by decide) (by decide), xR, hR]
    · rw [c5 dC2 (by decide) (by decide), xC, hC]
    · rw [c5 dS (by decide) (by decide), xS, hS]
    · rw [c5 dB (by decide) (by decide), xB, hBv]
    · rw [c5 dONE (by decide) (by decide), xO, hO]
    · rw [← hd.2]
    · intro j hj
      rw [c1 j, c2 j]
      by_cases hjr : j = r
      · subst hjr; simp only [if_true]
        rw [xa, harr I.bk g.bk_ck g.bk_cv, harr I.bv g.bv_ck g.bv_cv, hl.1, hl.2, hd.1]
        exact ⟨rfl, rfl⟩
      · simp only [hjr, if_false]; rw [xa]; exact hck j (by omega)
    · intro u h1 h2; rw [c3 u h1 h2, xa, harr u h1 h2]
    · rw [c6, xe, he]
  have hBd' : (m : ℤ) + 1 ≤ Bd := by omega
  unfold ds_mprog
  refine (Runs.seqs_cons' (ds_sub dX dP dS B) fun B1 e1 =>
    Runs.seqs_cons' (ds_sub dY dQ dS B1) fun B2 e2 =>
    Runs.seqs_cons' (c1 := 235) (P1 := ds_MInv I A Lk Bk m (r + 1) r) ?_ fun B3 h3 =>
    Runs.seqs_cons' (ds_add dR dR dONE B3) fun B4 e4 =>
    Runs.seqs_cons' (ds_add dC2 dC2 dONE B4) fun B5 e5 =>
      (Runs.seqs_nil' B5).mono (le_refl 0) (fun A' (e : A' = B5) => ?_)).mono (by norm_num)
      (fun _ h => h)
  ·
    have f2 : B2.v dX = BitVec.ofInt W ((p : ℤ) - ((m + 1 : ℕ) : ℤ)) ∧
        B2.v dY = BitVec.ofInt W ((q : ℤ) - ((m + 1 : ℕ) : ℤ)) ∧
        (∀ y, y ≠ dX → y ≠ dY → B2.v y = B.v y) ∧ B2.a = B.a ∧ B2.e = B.e := by
      subst e1 e2
      refine ⟨?_, ?_, fun y h1 h2 => ?_, rfl, rfl⟩
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hP, hS]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hQ, hS]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]
    obtain ⟨vX, vY, fv, fa, fe⟩ := f2
    have xv : ∀ y, y ≠ dX → y ≠ dY → B2.v y = B.v y := fv
    by_cases hpn : p < m + 1
    · have cX : (B2.v dX).toInt < 0 := by
        rw [vX, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega
      refine (Runs.iteT' (k := 234) cX ?_).mono (by norm_num) (fun _ h => h)
      have hLp := ds_drop_getD Lk d (p := p) (by omega)
      by_cases hqn : q < m + 1
      · have cY : (B2.v dY).toInt < 0 := by
          rw [vY, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega
        refine (Runs.iteT' (k := 232) cY ?_).mono (by norm_num) (fun _ h => h)
        have hBq := ds_drop_getD Bk d (p := q) (by omega)
        refine (Runs.seqs_cons' (ds_add dT dB dP B2) fun B3 e3 =>
          Runs.seqs_cons' (ds_agetI dU I.lk dT B3 hw (k := m + p) (by omega) (by
            subst e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, xv dB (by decide) (by decide), xv dP (by decide) (by decide), hBv, hP]
            (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun B4 e4 =>
          Runs.seqs_cons' (ds_agetI dV I.bk dQ B4 hw (k := q) (by omega) (by
            subst e3 e4; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, xv dQ (by decide) (by decide), hQ])) fun B5 e5 =>
          Runs.seqs_cons' (ltS_runs dV dU dLT dD (by decide) (by decide) (by decide) B5)
            fun B6 h6 =>
          Runs.seqs_one (c := 130) ?_).mono (by norm_num) (fun _ h => h)
        obtain ⟨l1, l2, l3, l4⟩ := h6
        subst e5 e4 e3
        have v6 : ∀ y, y ≠ dLT → y ≠ dD → y ≠ dV → y ≠ dU → y ≠ dT → y ≠ dX → y ≠ dY →
            B6.v y = B.v y := by
          intro y a1 a2 a3 a4 a5 a6 a7
          rw [l2 y a1 a2]; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a3, a4, a5]; exact xv y a6 a7
        have a6 : B6.a = B.a := by rw [l3]; funext t l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; rw [fa]
        have e6 : B6.e = B.e := by rw [l4]; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; exact fe
        have kL : B.a I.lk (m + p) = (Lk.getD p d).1 := by rw [harr I.lk g.lk_ck g.lk_cv]; exact (hLa p hpn).1
        have kB : B.a I.bk q = (Bk.getD q d).1 := by rw [harr I.bk g.bk_ck g.bk_cv]; exact (hBa q hqn).1
        by_cases hlt : (Bk.getD q d).1.toInt < (Lk.getD p d).1.toInt
        · have c : (B6.v dLT).toInt < 0 := by
            rw [l1]; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, fa, kL, kB]
            rw [if_pos hlt]; unfold bTrue
            rw [ds_toInt_ofInt hw (by omega) (by omega)]; omega
          refine (Runs.iteT' c (ds_takeB g B6 hw (q := q) (r := r) (by omega) (by omega) ?_ ?_ ?_)).mono
            (by norm_num) (fun B' h => finB B6 B' hqn ?_ ?_ ?_ ?_ ?_ ?_ ?_ a6 e6 h)
          · rw [v6 dQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hQ]
          · rw [v6 dR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR]
          · rw [v6 dONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hO]
          · rw [hLp, hBq, List.cons_merge_cons]
            have : dle W (Lk.getD p d) (Bk.getD q d) = false := by
              unfold dle; simp only [decide_eq_false_iff_not, not_le]; exact hlt
            rw [this, ← hBq]; rfl
          all_goals (first
            | exact v6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · have c : ¬ (B6.v dLT).toInt < 0 := by
            rw [l1]; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, fa, kL, kB]
            rw [if_neg hlt]; unfold bFalse
            rw [ds_toInt_ofInt hw (by omega) (by omega)]; omega
          refine (Runs.iteF' c (ds_takeL g B6 hw (m := m) (p := p) (r := r) (by omega) (by omega) ?_ ?_ ?_ ?_)).mono
            (by norm_num) (fun B' h => finL B6 B' hpn ?_ ?_ ?_ ?_ ?_ ?_ ?_ a6 e6 h)
          · rw [v6 dB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBv]
          · rw [v6 dP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP]
          · rw [v6 dR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR]
          · rw [v6 dONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hO]
          · rw [hLp, hBq, List.cons_merge_cons]
            have : dle W (Lk.getD p d) (Bk.getD q d) = true := by
              unfold dle; simp only [decide_eq_true_iff]; omega
            rw [this, if_pos rfl]
          all_goals (first
            | exact v6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      · have cY : ¬ (B2.v dY).toInt < 0 := by
          rw [vY, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega
        have hqe : q = m + 1 := by omega
        refine (Runs.iteF' cY (ds_takeL g B2 hw (m := m) (p := p) (r := r) (by omega) (by omega) ?_ ?_ ?_ ?_)).mono
            (by norm_num) (fun B' h => finL B2 B' hpn ?_ ?_ ?_ ?_ ?_ ?_ ?_ fa fe h)
        · rw [xv dB (by decide) (by decide), hBv]
        · rw [xv dP (by decide) (by decide), hP]
        · rw [xv dR (by decide) (by decide), hR]
        · rw [xv dONE (by decide) (by decide), hO]
        · have h0 : Bk.drop q = [] := by rw [hqe, ← hBlen, List.drop_length]
          rw [h0, List.merge_right, List.merge_right, hLp]
        all_goals (first | exact xv _ (by decide) (by decide))
    · have cX : ¬ (B2.v dX).toInt < 0 := by
        rw [vX, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega
      have hqn : q < m + 1 := by omega
      have hpe : p = m + 1 := by omega
      have hBq := ds_drop_getD Bk d (p := q) (by omega)
      refine (Runs.iteF' cX (ds_takeB g B2 hw (q := q) (r := r) (by omega) (by omega) ?_ ?_ ?_)).mono
        (by norm_num) (fun B' h => finB B2 B' hqn ?_ ?_ ?_ ?_ ?_ ?_ ?_ fa fe h)
      · rw [xv dQ (by decide) (by decide), hQ]
      · rw [xv dR (by decide) (by decide), hR]
      · rw [xv dONE (by decide) (by decide), hO]
      · have h0 : Lk.drop p = [] := by rw [hpe, ← hLlen, List.drop_length]
        rw [h0, List.nil_merge, List.nil_merge, hBq]
      all_goals (first | exact xv _ (by decide) (by decide))
  · subst e e5 e4
    obtain ⟨p', q', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h3
    refine ⟨p', q', a1, a2, a3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a11, a12, fun u h1 h2 => ?_, ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a4]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a5]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a6, a10]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a7, a10]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a8]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a9]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a10]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; exact a13 u h1 h2
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; exact a14

theorem ds_merge_spec {I : DI} (g : DSGood I) (A : St W) (Lk Bk : List (DE W)) {Bd m i : ℕ}
    (hw : Win W Bd) (hBd : 2 * m + 2 ≤ Bd) (hi : i ≤ Bd)
    (hLlen : Lk.length = m + 1) (hBlen : Bk.length = m + 1)
    (hLa : ∀ j < m + 1, A.a I.lk (m + j) = (Lk.getD j (0, 0)).1 ∧
      A.a I.lv (m + j) = (Lk.getD j (0, 0)).2)
    (hBa : ∀ j < m + 1, A.a I.bk j = (Bk.getD j (0, 0)).1 ∧ A.a I.bv j = (Bk.getD j (0, 0)).2)
    (hI : A.v dI = BitVec.ofInt W (i : ℤ)) (hO : A.v dONE = BitVec.ofInt W 1)
    (hpw : A.a I.pw i = BitVec.ofInt W ((m + 1 : ℕ) : ℤ)) :
    Runs O (dmerge I) A (500 * (m + 1) + 50) (fun A' =>
      (∀ j < 2 * (m + 1), A'.a I.ck j = ((Lk.merge Bk (dle W)).getD j (0, 0)).1 ∧
        A'.a I.cv j = ((Lk.merge Bk (dle W)).getD j (0, 0)).2) ∧
      A'.v dS = BitVec.ofInt W ((m + 1 : ℕ) : ℤ) ∧ (∀ y, y ∉ ds_wv (dmerge I) → A'.v y = A.v y) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → A'.a u = A.a u) ∧ A'.e = A.e) := by
  have hW := ds_win_W hw
  have hloop := ds_loop_gen (O := O) dC2 (ds_mprog I) (2 * (m + 1)) (fun _ => 245)
    (fun r B => ds_MInv I A Lk Bk m r r B) (fun r B hr (hB : ds_MInv I A Lk Bk m r r B) => by
      obtain ⟨p, q, -, -, -, -, -, -, hC, -⟩ := hB
      rw [hC, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega)
    (fun r hr B hB => ds_mbody g A Lk Bk hw hBd hLlen hBlen hLa hBa r hr B hB)
  refine (Runs.frame (O := O) (s := dmerge I) (P := fun A' =>
      (∀ j < 2 * (m + 1), A'.a I.ck j = ((Lk.merge Bk (dle W)).getD j (0, 0)).1 ∧
        A'.a I.cv j = ((Lk.merge Bk (dle W)).getD j (0, 0)).2) ∧
      A'.v dS = BitVec.ofInt W ((m + 1 : ℕ) : ℤ) ∧
      (∀ u, u ≠ I.ck → u ≠ I.cv → A'.a u = A.a u) ∧ A'.e = A.e) ?_).mono le_rfl
    (fun A' ⟨⟨h1, h2, h3, h4⟩, f1, _, _⟩ => ⟨h1, h2, f1, h3, h4⟩)
  rw [ds_dmerge_eq]
  refine (Runs.seqs_cons' (ds_agetI dS I.pw dI A hw hi hI) fun B1 e1 =>
    Runs.seqs_cons' (ds_sub dB dS dONE B1) fun B2 e2 =>
    Runs.seqs_cons' (ds_setc dP 0 B2) fun B3 e3 =>
    Runs.seqs_cons' (ds_setc dQ 0 B3) fun B4 e4 =>
    Runs.seqs_cons' (ds_setc dR 0 B4) fun B5 e5 =>
    Runs.seqs_cons' (ds_setc dC2 0 B5) fun B6 e6 =>
    Runs.seqs_cons' (ds_sub dC2 dC2 dS B6) fun B7 e7 =>
    Runs.seqs_cons' (ds_sub dC2 dC2 dS B7) fun B8 e8 =>
    Runs.seqs_cons' (hloop B8 ?_) fun B9 h9 =>
      (Runs.seqs_nil' B9).mono (le_refl 0) (fun A' (e : A' = B9) => ?_)).mono ?_ (fun _ h => h)
  · subst e8 e7 e6 e5 e4 e3 e2 e1
    refine ⟨0, 0, rfl, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, fun j hj => absurd hj (by omega),
      fun u _ _ => ?_, ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw, hO]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hO]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
  · subst e
    obtain ⟨p, q, -, -, -, -, -, -, -, hS, -, -, -, hck, harr, he⟩ := h9
    exact ⟨hck, hS, harr, he⟩
  · simp only [cC_0, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

def ds_cprog (I : DI) : HS :=
  seqs [ .aget dU I.ck dR, .aset I.bk dR dU, .aget dU I.cv dR, .aset I.bv dR dU,
         .add dR dR dONE, .add dC2 dC2 dONE ]

theorem ds_dcopy_eq (I : DI) : dcopyCB I = seqs [ .setc dR 0, .setc dC2 0, .sub dC2 dC2 dS,
    .sub dC2 dC2 dS, .loop dC2 (ds_cprog I) ] := rfl

theorem ds_copy_spec {I : DI} (g : DSGood I) (A : St W) {Bd n : ℕ} (hw : Win W Bd)
    (hBd : 2 * n ≤ Bd) (hS : A.v dS = BitVec.ofInt W (n : ℤ)) (hO : A.v dONE = BitVec.ofInt W 1) :
    Runs O (dcopyCB I) A (260 * n + 20) (fun A' =>
      (∀ j < 2 * n, A'.a I.bk j = A.a I.ck j ∧ A'.a I.bv j = A.a I.cv j) ∧
      (∀ y, y ∉ ds_wv (dcopyCB I) → A'.v y = A.v y) ∧
      (∀ u, u ≠ I.bk → u ≠ I.bv → A'.a u = A.a u) ∧ A'.e = A.e) := by
  have hW := ds_win_W hw
  let Inv : ℕ → St W → Prop := fun r B =>
    B.v dR = BitVec.ofInt W (r : ℤ) ∧ B.v dC2 = BitVec.ofInt W ((r : ℤ) - 2 * (n : ℤ)) ∧
    B.v dONE = BitVec.ofInt W 1 ∧
    (∀ j < r, B.a I.bk j = A.a I.ck j ∧ B.a I.bv j = A.a I.cv j) ∧
    (∀ u, u ≠ I.bk → u ≠ I.bv → B.a u = A.a u) ∧ B.e = A.e
  have hloop := ds_loop_gen (O := O) dC2 (ds_cprog I) (2 * n) (fun _ => 125) Inv
    (fun r B hr (hB : Inv r B) => by
      rw [hB.2.1, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; omega)
    (fun r hr B (hB : Inv r B) => by
      obtain ⟨hR, hC, hO', hbk, harr, he⟩ := hB
      unfold ds_cprog
      refine (Runs.seqs_cons' (ds_agetI dU I.ck dR B hw (k := r) (by omega) hR) fun B1 e1 =>
        Runs.seqs_cons' (ds_asetI I.bk dR dU B1 hw (k := r) (by omega) (by subst e1; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR]))
          fun B2 e2 =>
        Runs.seqs_cons' (ds_agetI dU I.cv dR B2 hw (k := r) (by omega) (by subst e1 e2; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR]))
          fun B3 e3 =>
        Runs.seqs_cons' (ds_asetI I.bv dR dU B3 hw (k := r) (by omega)
          (by subst e1 e2 e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR])) fun B4 e4 =>
        Runs.seqs_cons' (ds_add dR dR dONE B4) fun B5 e5 =>
        Runs.seqs_cons' (ds_add dC2 dC2 dONE B5) fun B6 e6 =>
          (Runs.seqs_nil' B6).mono (le_refl 0) (fun A' (e : A' = B6) => ?_)).mono (by norm_num)
          (fun _ h => h)
      subst e e6 e5 e4 e3 e2 e1
      refine ⟨?_, ?_, ?_, fun j hj => ?_, fun u h1 h2 => ?_, ?_⟩
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR, hO']; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hC, hO']; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hO']
      · by_cases hjr : j = r
        · subst hjr; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, harr I.ck g.bk_ck.symm g.bv_ck.symm, harr I.cv g.bk_cv.symm g.bv_cv.symm]
        · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hjr]; exact hbk j (by omega)
      · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]; exact congrFun (harr u h1 h2) l
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, he])
  refine (Runs.frame (O := O) (s := dcopyCB I) (P := fun A' =>
      (∀ j < 2 * n, A'.a I.bk j = A.a I.ck j ∧ A'.a I.bv j = A.a I.cv j) ∧
      (∀ u, u ≠ I.bk → u ≠ I.bv → A'.a u = A.a u) ∧ A'.e = A.e) ?_).mono le_rfl
    (fun A' ⟨⟨h1, h2, h3⟩, f1, _, _⟩ => ⟨h1, f1, h2, h3⟩)
  rw [ds_dcopy_eq]
  refine (Runs.seqs_cons' (ds_setc dR 0 A) fun B1 e1 =>
    Runs.seqs_cons' (ds_setc dC2 0 B1) fun B2 e2 =>
    Runs.seqs_cons' (ds_sub dC2 dC2 dS B2) fun B3 e3 =>
    Runs.seqs_cons' (ds_sub dC2 dC2 dS B3) fun B4 e4 =>
    Runs.seqs_cons' (hloop B4 ?_) fun B9 h9 =>
      (Runs.seqs_nil' B9).mono (le_refl 0) (fun A' (e : A' = B9) => ?_)).mono ?_ (fun _ h => h)
  · subst e4 e3 e2 e1
    refine ⟨?_, ?_, ?_, fun j hj => absurd hj (by omega), fun u _ _ => ?_, ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hS]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hO]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
  · subst e
    exact ⟨h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2⟩
  · simp only [cC_0, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

def ds_pprog (I : DI) : HS :=
  seqs [ .add dT dB dR, .aget dU I.bk dR, .aset I.lk dT dU, .aget dU I.bv dR,
         .aset I.lv dT dU, .add dR dR dONE, .add dC2 dC2 dONE ]

theorem ds_dplace_eq (I : DI) : dplace I = seqs [ .aget dS I.pw dI, .sub dB dS dONE, .setc dR 0,
    .setc dC2 0, .sub dC2 dC2 dS, .loop dC2 (ds_pprog I) ] := rfl

theorem ds_place_spec {I : DI} (g : DSGood I) (A : St W) {Bd m i : ℕ} (hw : Win W Bd)
    (hBd : 2 * m + 2 ≤ Bd) (hi : i ≤ Bd)
    (hI : A.v dI = BitVec.ofInt W (i : ℤ)) (hO : A.v dONE = BitVec.ofInt W 1)
    (hpw : A.a I.pw i = BitVec.ofInt W ((m + 1 : ℕ) : ℤ)) :
    Runs O (dplace I) A (130 * (m + 1) + 50) (fun A' =>
      (∀ l, A'.a I.lk l = if m ≤ l ∧ l < m + (m + 1) then A.a I.bk (l - m) else A.a I.lk l) ∧
      (∀ l, A'.a I.lv l = if m ≤ l ∧ l < m + (m + 1) then A.a I.bv (l - m) else A.a I.lv l) ∧
      (∀ y, y ∉ ds_wv (dplace I) → A'.v y = A.v y) ∧
      (∀ u, u ≠ I.lk → u ≠ I.lv → A'.a u = A.a u) ∧ A'.e = A.e) := by
  have hW := ds_win_W hw
  let Inv : ℕ → St W → Prop := fun r B =>
    B.v dR = BitVec.ofInt W (r : ℤ) ∧ B.v dC2 = BitVec.ofInt W ((r : ℤ) - ((m + 1 : ℕ) : ℤ)) ∧
    B.v dONE = BitVec.ofInt W 1 ∧ B.v dB = BitVec.ofInt W (m : ℤ) ∧
    (∀ l, B.a I.lk l = if m ≤ l ∧ l < m + r then A.a I.bk (l - m) else A.a I.lk l) ∧
    (∀ l, B.a I.lv l = if m ≤ l ∧ l < m + r then A.a I.bv (l - m) else A.a I.lv l) ∧
    (∀ u, u ≠ I.lk → u ≠ I.lv → B.a u = A.a u) ∧ B.e = A.e
  have hloop := ds_loop_gen (O := O) dC2 (ds_pprog I) (m + 1) (fun _ => 125) Inv
    (fun r B hr (hB : Inv r B) => by
      rw [hB.2.1, ds_neg_iff hw (by push_cast; omega) (by push_cast; omega)]; push_cast; omega)
    (fun r hr B (hB : Inv r B) => by
      obtain ⟨hR, hC, hO', hB', hlk, hlv, harr, he⟩ := hB
      unfold ds_pprog
      have hT : B.v dB + B.v dR = BitVec.ofInt W ((m + r : ℕ) : ℤ) := by rw [hB', hR]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      refine (Runs.seqs_cons' (ds_add dT dB dR B) fun B0 e0 =>
        Runs.seqs_cons' (ds_agetI dU I.bk dR B0 hw (k := r) (by omega) (by subst e0; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR]))
          fun B1 e1 =>
        Runs.seqs_cons' (ds_asetI I.lk dT dU B1 hw (k := m + r) (by omega) (by subst e0 e1; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hT]))
          fun B2 e2 =>
        Runs.seqs_cons' (ds_agetI dU I.bv dR B2 hw (k := r) (by omega) (by subst e0 e1 e2; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR]))
          fun B3 e3 =>
        Runs.seqs_cons' (ds_asetI I.lv dT dU B3 hw (k := m + r) (by omega)
          (by subst e0 e1 e2 e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hT])) fun B4 e4 =>
        Runs.seqs_cons' (ds_add dR dR dONE B4) fun B5 e5 =>
        Runs.seqs_cons' (ds_add dC2 dC2 dONE B5) fun B6 e6 =>
          (Runs.seqs_nil' B6).mono (le_refl 0) (fun A' (e : A' = B6) => ?_)).mono (by norm_num)
          (fun _ h => h)
      subst e e6 e5 e4 e3 e2 e1 e0
      have kb : B.a I.bk r = A.a I.bk (m + r - m) := by
        rw [harr I.bk g.lk_bk.symm g.lv_bk.symm]; congr 1; omega
      have kv : B.a I.bv r = A.a I.bv (m + r - m) := by
        rw [harr I.bv g.lk_bv.symm g.lv_bv.symm]; congr 1; omega
      refine ⟨?_, ?_, ?_, ?_, fun l => ?_, fun l => ?_, fun u h1 h2 => ?_, ?_⟩
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hR, hO']; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hC, hO']; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hO']
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hB']
      · by_cases hl : l = m + r
        · subst hl; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, kb]; rw [if_pos (by omega)]
        · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hl, hlk l]
          by_cases h1 : m ≤ l ∧ l < m + r
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
      · by_cases hl : l = m + r
        · subst hl; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, kv]; rw [if_pos (by omega)]
        · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hl, hlv l]
          by_cases h1 : m ≤ l ∧ l < m + r
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)]
      · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, h1, h2]; exact congrFun (harr u h1 h2) l
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, he])
  refine (Runs.frame (O := O) (s := dplace I) (P := fun A' =>
      (∀ l, A'.a I.lk l = if m ≤ l ∧ l < m + (m + 1) then A.a I.bk (l - m) else A.a I.lk l) ∧
      (∀ l, A'.a I.lv l = if m ≤ l ∧ l < m + (m + 1) then A.a I.bv (l - m) else A.a I.lv l) ∧
      (∀ u, u ≠ I.lk → u ≠ I.lv → A'.a u = A.a u) ∧ A'.e = A.e) ?_).mono le_rfl
    (fun A' ⟨⟨h1, h2, h3, h4⟩, f1, _, _⟩ => ⟨h1, h2, f1, h3, h4⟩)
  rw [ds_dplace_eq]
  refine (Runs.seqs_cons' (ds_agetI dS I.pw dI A hw hi hI) fun B0 e0 =>
    Runs.seqs_cons' (ds_sub dB dS dONE B0) fun B1 e1 =>
    Runs.seqs_cons' (ds_setc dR 0 B1) fun B2 e2 =>
    Runs.seqs_cons' (ds_setc dC2 0 B2) fun B3 e3 =>
    Runs.seqs_cons' (ds_sub dC2 dC2 dS B3) fun B4 e4 =>
    Runs.seqs_cons' (hloop B4 ?_) fun B9 h9 =>
      (Runs.seqs_nil' B9).mono (le_refl 0) (fun A' (e : A' = B9) => ?_)).mono ?_ (fun _ h => h)
  · subst e4 e3 e2 e1 e0
    refine ⟨?_, ?_, ?_, ?_, fun l => ?_, fun l => ?_, fun u _ _ => ?_, ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hO]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw, hO]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; rw [if_neg (by omega)]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; rw [if_neg (by omega)]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
  · subst e
    exact ⟨h9.2.2.2.2.1, h9.2.2.2.2.2.1, h9.2.2.2.2.2.2.1, h9.2.2.2.2.2.2.2⟩
  · simp only [cC_0, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def ds_casc (L : ℕ → List (DE W)) (x : DE W) : ℕ → List (DE W)
  | 0 => [x]
  | k + 1 => (L k).merge (ds_casc L x k) (dle W)

theorem ds_casc_len (L : ℕ → List (DE W)) (x : DE W) (k : ℕ)
    (h : ∀ i < k, (L i).length = 2 ^ i) : (ds_casc L x k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ds_casc, List.length_merge, ih (fun i hi => h i (by omega)), h k (by omega)]
    ring

theorem ds_casc_mem (L : ℕ → List (DE W)) (x : DE W) (k : ℕ) (e : DE W) :
    e ∈ ds_casc L x k ↔ e = x ∨ ∃ i < k, e ∈ L i := by
  induction k with
  | zero => simp [ds_casc]
  | succ k ih =>
    simp only [ds_casc, List.mem_merge, ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨k, by omega, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hik : i = k
        · subst hik; exact Or.inl h
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

theorem ds_merge_strict (l1 l2 : List (DE W))
    (h1 : l1.Pairwise (fun a b => a.1.toInt < b.1.toInt))
    (h2 : l2.Pairwise (fun a b => a.1.toInt < b.1.toInt))
    (hd : ∀ a ∈ l1, ∀ b ∈ l2, a.1 ≠ b.1) :
    (l1.merge l2 (dle W)).Pairwise (fun a b => a.1.toInt < b.1.toInt) := by
  have hle : (l1.merge l2 (dle W)).Pairwise (fun a b => dle W a b = true) := by
    apply List.pairwise_merge
    · intro a b c hab hbc; unfold dle at *; simp only [decide_eq_true_iff] at *; omega
    · intro a b; unfold dle; simp only [Bool.or_eq_true, decide_eq_true_iff]; omega
    · exact h1.imp (fun h => by unfold dle; simp only [decide_eq_true_iff]; omega)
    · exact h2.imp (fun h => by unfold dle; simp only [decide_eq_true_iff]; omega)
  have hne : (l1.merge l2 (dle W)).Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [List.Perm.pairwise_iff (fun h => Ne.symm h) (List.merge_perm_append (dle W)),
      List.pairwise_append]
    refine ⟨h1.imp (fun h e => by rw [e] at h; omega), h2.imp (fun h e => by rw [e] at h; omega),
      hd⟩
  refine (hle.and hne).imp ?_
  rintro a b ⟨h, h'⟩
  unfold dle at h; simp only [decide_eq_true_iff] at h
  have : a.1.toInt ≠ b.1.toInt := fun e => h' (BitVec.toInt_inj.mp e)
  omega

theorem ds_casc_strict (L : ℕ → List (DE W)) (x : DE W) (k : ℕ)
    (hs : ∀ i, (L i).Pairwise (fun a b => a.1.toInt < b.1.toInt))
    (hdis : ∀ i i' e e', e ∈ L i → e' ∈ L i' → e.1 = e'.1 → i = i')
    (hab : ∀ i e, e ∈ L i → e.1 ≠ x.1) :
    (ds_casc L x k).Pairwise (fun a b => a.1.toInt < b.1.toInt) := by
  induction k with
  | zero => simp [ds_casc]
  | succ k ih =>
    apply ds_merge_strict _ _ (hs k) ih
    intro a ha b hb e
    rcases (ds_casc_mem L x k b).1 hb with rfl | ⟨i, hi, hb'⟩
    · exact hab k a ha e
    · have := hdis k i a b ha hb' e; omega

def ds_newL (L : ℕ → List (DE W)) (x : DE W) (ν : ℕ) (i : ℕ) : List (DE W) :=
  if i < ν then [] else if i = ν then ds_casc L x ν else L i

theorem ds_final {I : DI} (A A' : St W) (M : BitVec W → BitVec W) (N : ℕ)
    (L : ℕ → List (DE W)) (x : DE W)
    (hL : DInvL I A M N L) (hab : ∀ i e, e ∈ L i → e.1 ≠ x.1)
    (hkv : A'.v I.kv = BitVec.ofNat W (Nat.size (N + 1)))
    (hpw : ∀ i ≤ Nat.size (N + 1), A'.a I.pw i = BitVec.ofNat W (2 ^ i))
    (hoc : ∀ i, A'.a I.oc i =
      if i < ds_nu N then 0 else if i = ds_nu N then 1 else A.a I.oc i)
    (hlk : ∀ l, A'.a I.lk l = if 2 ^ ds_nu N - 1 ≤ l ∧ l < 2 ^ ds_nu N - 1 + 2 ^ ds_nu N then
      ((ds_casc L x (ds_nu N)).getD (l - (2 ^ ds_nu N - 1)) (0, 0)).1 else A.a I.lk l)
    (hlv : ∀ l, A'.a I.lv l = if 2 ^ ds_nu N - 1 ≤ l ∧ l < 2 ^ ds_nu N - 1 + 2 ^ ds_nu N then
      ((ds_casc L x (ds_nu N)).getD (l - (2 ^ ds_nu N - 1)) (0, 0)).2 else A.a I.lv l) :
    DInvL I A' (Function.update M x.1 x.2) (N + 1) (ds_newL L x (ds_nu N)) := by
  obtain ⟨-, Hoc, -, Hlen, Hs, Hlk, Hdis, HM, H0⟩ := hL
  obtain ⟨n1, n2, n3⟩ := ds_nu_facts N
  set ν := ds_nu N
  have hlenlt : ∀ i < ν, (L i).length = 2 ^ i := fun i hi => by rw [Hlen i, if_pos (n1 i hi)]
  have hcl : (ds_casc L x ν).length = 2 ^ ν := ds_casc_len L x ν hlenlt
  have hLν : L ν = [] := List.eq_nil_of_length_eq_zero (by rw [Hlen ν, n2]; rfl)
  have hmem : ∀ i e, e ∈ ds_newL L x ν i ↔
      (i = ν ∧ (e = x ∨ ∃ i0 < ν, e ∈ L i0)) ∨ (ν < i ∧ e ∈ L i) := by
    intro i e
    unfold ds_newL
    by_cases h1 : i < ν
    · simp only [h1, if_true, List.not_mem_nil, false_iff, not_or, not_and]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases h2 : i = ν
      · subst h2; simp only [lt_irrefl, if_false, if_true, ds_casc_mem, true_and]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, -⟩)
          · exact h
          · first | exact h.elim | exact (lt_irrefl _ h).elim | simp_all
      · simp only [h1, h2, if_false, false_and, false_or]
        constructor
        · intro h; exact ⟨by omega, h⟩
        · intro h; exact h.2
  have hpow : ∀ i, ν < i → 2 ^ ν - 1 + 2 ^ ν ≤ 2 ^ i - 1 := by
    intro i hi
    have : 2 ^ (ν + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
    rw [pow_succ] at *; omega
  refine ⟨hkv, fun i => ?_, hpw, fun i => ?_, fun i => ?_, fun i j hj => ?_, ?_, ?_, ?_⟩
  · rw [hoc i, n3 i]
    by_cases h1 : i < ν
    · simp [h1]
    · by_cases h2 : i = ν
      · simp [h2]
      · simp only [h1, h2, if_false]; exact Hoc i
  · unfold ds_newL
    rw [n3 i]
    by_cases h1 : i < ν
    · simp [h1]
    · by_cases h2 : i = ν
      · subst h2; simp [hcl]
      · simp only [h1, h2, if_false]; exact Hlen i
  · unfold ds_newL
    by_cases h1 : i < ν
    · simp [h1]
    · by_cases h2 : i = ν
      · subst h2; simp only [lt_irrefl, if_false, if_true]
        exact ds_casc_strict L x _ Hs Hdis hab
      · simp only [h1, h2, if_false]; exact Hs i
  · unfold ds_newL at hj ⊢
    by_cases h1 : i < ν
    · simp [h1] at hj
    · by_cases h2 : i = ν
      · subst h2; simp only [lt_irrefl, if_false, if_true] at hj ⊢
        rw [hcl] at hj
        rw [hlk, hlv, if_pos (by omega), if_pos (by omega)]
        rw [Nat.add_sub_cancel_left]; exact ⟨rfl, rfl⟩
      · simp only [h1, h2, if_false] at hj ⊢
        have hi : ν < i := by omega
        have := hpow i hi
        rw [hlk, hlv, if_neg (by omega), if_neg (by omega)]
        exact Hlk i j hj
  · intro i i' e e' he he' hee
    rcases (hmem i e).1 he with ⟨hi, hx | ⟨i0, hi0, h0⟩⟩ | ⟨hi, h⟩ <;>
      rcases (hmem i' e').1 he' with ⟨hi', hx' | ⟨i0', hi0', h0'⟩⟩ | ⟨hi', h'⟩
    all_goals first
      | omega
      | (subst hx; exact absurd hee.symm (hab _ _ h'))
      | (subst hx'; exact absurd hee (hab _ _ h))
      | (have := Hdis _ _ _ _ h0 h' hee; omega)
      | (have := Hdis _ _ _ _ h h0' hee; omega)
      | exact Hdis _ _ _ _ h h' hee
  · intro i e he
    rcases (hmem i e).1 he with ⟨-, rfl | ⟨i0, -, h0⟩⟩ | ⟨-, h⟩
    · simp
    · rw [Function.update_of_ne (hab _ _ h0)]; exact HM _ _ h0
    · rw [Function.update_of_ne (hab _ _ h)]; exact HM _ _ h
  · intro k hk
    have hxk : x.1 ≠ k := hk ν x ((hmem ν x).2 (Or.inl ⟨rfl, Or.inl rfl⟩))
    rw [Function.update_of_ne (Ne.symm hxk)]
    apply H0
    intro i e he
    by_cases h1 : i < ν
    · exact hk ν e ((hmem ν e).2 (Or.inl ⟨rfl, Or.inr ⟨i, h1, he⟩⟩))
    · by_cases h2 : i = ν
      · subst h2; rw [hLν] at he; simp at he
      · exact hk i e ((hmem i e).2 (Or.inr ⟨by omega, he⟩))

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem ds_zero' : (0 : BitVec W) = BitVec.ofInt W 0 := ds_ofInt_zero.symm


theorem ds_nm_merge (I : DI) (y : Fin NV)
    (h : y.val < 7 ∨ y.val = 8 ∨ y.val = 19 ∨ y.val = 20 ∨ 23 ≤ y.val) : y ∉ ds_wv (dmerge I) := by
  intro hy
  simp only [dmerge, takeL, takeB, ltS, seqs, ds_wv, List.mem_append, List.mem_cons,
    List.mem_nil_iff, List.nil_append, List.append_nil, or_false] at hy
  simp only [dI, dC2, dP, dQ, dR, dS, dB, dT, dX, dY, dLT, dD, dU, dV, Fin.ext_iff, NV] at hy
  omega

theorem ds_nm_copy (I : DI) (y : Fin NV) (h : y.val ≠ 7 ∧ y.val ≠ 11 ∧ y.val ≠ 21) :
    y ∉ ds_wv (dcopyCB I) := by
  intro hy
  simp only [dcopyCB, seqs, ds_wv, List.mem_append, List.mem_cons,
    List.mem_nil_iff, List.nil_append, List.append_nil, or_false] at hy
  simp only [dC2, dR, dU, Fin.ext_iff, NV] at hy
  omega

theorem ds_nm_place (I : DI) (y : Fin NV)
    (h : y.val ≠ 7 ∧ y.val ≠ 11 ∧ y.val ≠ 12 ∧ y.val ≠ 13 ∧ y.val ≠ 14 ∧ y.val ≠ 21) :
    y ∉ ds_wv (dplace I) := by
  intro hy
  simp only [dplace, seqs, ds_wv, List.mem_append, List.mem_cons,
    List.mem_nil_iff, List.nil_append, List.append_nil, or_false] at hy
  simp only [dC2, dR, dU, dS, dB, dT, Fin.ext_iff, NV] at hy
  omega

theorem ds_tail {I : DI} (g : DSGood I) (B : St W) {Bd ν s : ℕ} (hw : Win W Bd)
    (hs : s + 2 ≤ Bd) (hνs : ν ≤ s)
    (hI : B.v dI = BitVec.ofInt W (ν : ℤ)) (hkv : B.v I.kv = BitVec.ofNat W s)
    (hO : B.v dONE = BitVec.ofInt W 1) (hpw : ∀ i ≤ s, B.a I.pw i = BitVec.ofNat W (2 ^ i)) :
    Runs O (seqs [.sub dX dI I.kv, .ite dX .skip (seqs [ .aget dY I.pw I.kv, .add dY dY dY,
        .add I.kv I.kv dONE, .aset I.pw I.kv dY ])]) B 75
      (fun A' => A'.v I.kv = BitVec.ofNat W (if ν = s then s + 1 else s) ∧
        (∀ i ≤ (if ν = s then s + 1 else s), A'.a I.pw i = BitVec.ofNat W (2 ^ i)) ∧
        (∀ u, u ≠ I.pw → A'.a u = B.a u)) := by
  have hW := ds_win_W hw
  have hX : B.v dI - B.v I.kv = BitVec.ofInt W ((ν : ℤ) - s) := by rw [hI, hkv]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  refine (Runs.seqs_cons' (ds_sub dX dI I.kv B) fun B1 e1 =>
    Runs.seqs_one (c := 70) ?_).mono (by norm_num) (fun _ h => h)
  subst e1
  have kX : (I.kv = dX) = False := ds_kv_f' g dX (by decide)
  have kY : (I.kv = dY) = False := ds_kv_f' g dY (by decide)
  have kO : (dONE = I.kv) = False := ds_kv_f g dONE (by decide)
  by_cases hν : ν = s
  · subst hν
    have c : ¬ ((B.setv dX (B.v dI - B.v I.kv)).v dX).toInt < 0 := by
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hX]; rw [ds_toInt_ofInt hw (by omega) (by omega)]; omega
    refine (Runs.iteF' (k := 62) c ?_).mono (by norm_num) (fun _ h => h)
    refine Runs.seqs_cons' (ds_aget dY I.pw I.kv _ hw (k := ν) (by omega) (by simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hkv]))
      fun B2 e2 =>
      Runs.seqs_cons' (ds_add dY dY dY B2) fun B3 e3 =>
      Runs.seqs_cons' (ds_add I.kv I.kv dONE B3) fun B4 e4 =>
      Runs.seqs_cons' (ds_asetI I.pw I.kv dY B4 hw (k := ν + 1) (by omega)
        (by subst e2 e3 e4; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hkv, hO, kX, kY, kO]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun B5 e5 =>
      (Runs.seqs_nil' B5).mono (le_refl 0) (fun A' (e : A' = B5) => ?_)
    subst e e5 e4 e3 e2
    simp only [if_true]
    refine ⟨?_, fun i hi => ?_, fun u hu => ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hkv, hO, kX, kY]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · by_cases hi' : i = ν + 1
      · subst hi'; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw ν le_rfl]
        rw [ds_ofNat_add, pow_succ]; congr 1; ring
      · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hi', hpw i (by omega)]
    · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hu]
  · have c : ((B.setv dX (B.v dI - B.v I.kv)).v dX).toInt < 0 := by
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hX]; rw [ds_toInt_ofInt hw (by omega) (by omega)]; omega
    refine (Runs.iteT' c (Runs.skip _)).mono (by norm_num) (fun A' (e : A' = _) => ?_)
    subst e
    simp only [hν, if_false]
    refine ⟨?_, fun i hi => ?_, fun u hu => ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hkv, kX]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hpw i hi]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]

def ds_iprog (I : DI) : HS :=
  seqs [ dmerge I, dcopyCB I, .setc dO 0, .aset I.oc dI dO, .add dI dI dONE,
         .aget dO I.oc dI, .setc dU 0, .sub dU dU dO ]

theorem ds_dinsert_eq (I : DI) : dinsert I =
    seqs [ .setc dONE 1, .setc dT 0, .aset I.bk dT dKEY, .aset I.bv dT dIN, .setc dI 0,
      .aget dO I.oc dI, .setc dU 0, .sub dU dU dO, .loop dU (ds_iprog I), dplace I,
      .aset I.oc dI dONE,
      .sub dX dI I.kv, .ite dX .skip (seqs [ .aget dY I.pw I.kv, .add dY dY dY,
        .add I.kv I.kv dONE, .aset I.pw I.kv dY ]) ] := rfl

theorem ds_geom (ν : ℕ) : ∑ k ∈ Finset.range ν, 2 ^ k + 1 = 2 ^ ν := by
  induction ν with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

def ds_CInv (I : DI) (A : St W) (N : ℕ) (L : ℕ → List (DE W)) (x : DE W) (k : ℕ) (B : St W) :
    Prop :=
  B.v dONE = BitVec.ofInt W 1 ∧ B.v dI = BitVec.ofInt W (k : ℤ) ∧
  B.v dU = BitVec.ofInt W (-(if N.testBit k then 1 else 0 : ℤ)) ∧ B.v I.kv = A.v I.kv ∧
  (∀ j < 2 ^ k, B.a I.bk j = ((ds_casc L x k).getD j (0, 0)).1 ∧
    B.a I.bv j = ((ds_casc L x k).getD j (0, 0)).2) ∧
  (∀ i, B.a I.oc i = if i < k then 0 else A.a I.oc i) ∧
  (∀ u, u ≠ I.oc → u ≠ I.bk → u ≠ I.bv → u ≠ I.ck → u ≠ I.cv → B.a u = A.a u)

theorem ds_cstep {I : DI} (g : DSGood I) (A : St W) (M : BitVec W → BitVec W) (N : ℕ)
    (L : ℕ → List (DE W)) (x : DE W) (hL : DInvL I A M N L) (hw : Win W (4 * N + 8))
    (k : ℕ) (hk : k < ds_nu N) (B : St W) (hB : ds_CInv I A N L x k B) :
    Runs O (ds_iprog I) B (760 * 2 ^ k + 136) (ds_CInv I A N L x (k + 1)) := by
  have hW := ds_win_W hw
  obtain ⟨-, hoc, hpw, hlen, -, hlk, -, -, -⟩ := hL
  obtain ⟨n1, -, -⟩ := ds_nu_facts N
  have hνs : ds_nu N ≤ Nat.size N := ds_nu_le_size N
  have hsN : Nat.size N ≤ N := ds_size_le_self N
  have hpν : 2 ^ ds_nu N ≤ N + 1 := ds_pow_nu_le N
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
  have e : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hk2 : 2 ^ (k + 1) ≤ 2 ^ ds_nu N := Nat.pow_le_pow_right (by norm_num) hk
  have hk2' : 2 * 2 ^ k ≤ N + 1 := by rw [pow_succ] at hk2; omega
  have hkN : k ≤ N := by omega
  have hlenlt : ∀ i < ds_nu N, (L i).length = 2 ^ i := fun i hi => by rw [hlen i, if_pos (n1 i hi)]
  have hcl : (ds_casc L x k).length = 2 ^ k :=
    ds_casc_len L x k (fun i hi => hlenlt i (by omega))
  have hm := ds_merge_spec (O := O) g B (L k) (ds_casc L x k) (m := 2 ^ k - 1) (i := k) hw
    (by omega) (by omega) (by rw [e]; exact hlenlt k hk) (by rw [e]; exact hcl)
    (fun j hj => by
      rw [b7 I.lk g.lk_oc g.lk_bk g.lk_bv g.lk_ck g.lk_cv,
        b7 I.lv g.lv_oc g.lv_bk g.lv_bv g.lv_ck g.lv_cv]
      exact hlk k j (by rw [hlenlt k hk]; omega))
    (fun j hj => b5 j (by omega)) b2 b1
    (by rw [e, b7 I.pw g.oc_pw.symm g.pw_bk g.pw_bv g.pw_ck g.pw_cv, hpw k (by omega),
      ds_ofNat_int])
  rw [e] at hm
  unfold ds_iprog
  refine (Runs.seqs_cons' hm fun B1 h1 =>
    Runs.seqs_cons' (c2 := 66) (ds_copy_spec g B1 (n := 2 ^ k) hw (by omega) h1.2.1 (by
      rw [h1.2.2.1 dONE (ds_nm_merge I dONE (by decide)), b1])) fun B2 h2 => ?_).mono
    (by omega) (fun _ h => h)
  obtain ⟨hck, hS, hfv, harr, he⟩ := h1
  obtain ⟨hbk, hfv2, harr2, he2⟩ := h2
  have c1 : B2.v dONE = BitVec.ofInt W 1 := by
    rw [hfv2 dONE (ds_nm_copy I dONE (by decide)), hfv dONE (ds_nm_merge I dONE (by decide)), b1]
  have c2 : B2.v dI = BitVec.ofInt W (k : ℤ) := by
    rw [hfv2 dI (ds_nm_copy I dI (by decide)), hfv dI (ds_nm_merge I dI (by decide)), b2]
  have c3 : B2.v I.kv = A.v I.kv := by
    have := g.kv
    rw [hfv2 I.kv (ds_nm_copy I I.kv (by omega)), hfv I.kv (ds_nm_merge I I.kv (by omega)), b4]
  have c4 : ∀ j < 2 ^ (k + 1), B2.a I.bk j = ((ds_casc L x (k + 1)).getD j (0, 0)).1 ∧
      B2.a I.bv j = ((ds_casc L x (k + 1)).getD j (0, 0)).2 := by
    intro j hj
    rw [pow_succ] at hj
    rw [(hbk j (by omega)).1, (hbk j (by omega)).2]
    exact hck j (by omega)
  have c5 : ∀ i, B2.a I.oc i = if i < k then 0 else A.a I.oc i := by
    intro i
    rw [harr2 I.oc g.oc_bk g.oc_bv, harr I.oc g.oc_ck g.oc_cv, b6 i]
  have c6 : ∀ u, u ≠ I.oc → u ≠ I.bk → u ≠ I.bv → u ≠ I.ck → u ≠ I.cv → B2.a u = A.a u := by
    intro u a1 a2 a3 a4 a5
    rw [harr2 u a2 a3, harr u a4 a5, b7 u a1 a2 a3 a4 a5]
  refine (Runs.seqs_cons' (ds_setc dO 0 B2) fun B3 e3 =>
    Runs.seqs_cons' (ds_asetI I.oc dI dO B3 hw (k := k) (by omega) (by subst e3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c2]))
      fun B4 e4 =>
    Runs.seqs_cons' (ds_add dI dI dONE B4) fun B5 e5 =>
    Runs.seqs_cons' (ds_agetI dO I.oc dI B5 hw (k := k + 1) (by omega)
      (by subst e3 e4 e5; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c2, c1]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun B6 e6 =>
    Runs.seqs_cons' (ds_setc dU 0 B6) fun B7 e7 =>
    Runs.seqs_cons' (ds_sub dU dU dO B7) fun B8 e8 =>
      (Runs.seqs_nil' B8).mono (le_refl 0) (fun A' (e : A' = B8) => ?_)).mono
    (by simp only [cC_0]; omega) (fun _ h => h)
  subst e e8 e7 e6 e5 e4 e3
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, fun i => ?_, fun u a1 a2 a3 a4 a5 => ?_⟩
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c1]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c1, c2]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c5, hoc]
    have hk1 : ¬ (k + 1 < k) := by omega
    have hk2 : ¬ (k + 1 = k) := by omega
    by_cases hb : N.testBit (k + 1) = true
    · simp only [hb, hk1, hk2, if_true, if_false]; (((try simp only [ds_ofNat_int, ds_one', ds_zero', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp only [hb, hk1, hk2, if_false, Bool.false_eq_true]; (((try simp only [ds_ofNat_int, ds_one', ds_zero', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c3]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c4 j hj]
  · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, c5]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik]
      by_cases h' : i < k
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]
  · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a1]; exact congrFun (c6 u a1 a2 a3 a4 a5) l

theorem ds_insert_spec {I : DI} (hI : I.Good) (A : St W) (M : BitVec W → BitVec W) (N : ℕ)
    (L : ℕ → List (DE W)) (hL : DInvL I A M N L) (hab : ∀ i e, e ∈ L i → e.1 ≠ A.v dKEY)
    (hw : Win W (4 * N + 8)) :
    Runs O (dinsert I) A (cIns * 2 ^ ds_nu N + 45)
      (fun A' => DInv I A' (Function.update M (A.v dKEY) (A.v dIN)) (N + 1)) := by
  have g := ds_good hI
  have hW := ds_win_W hw
  have hL0 := hL
  obtain ⟨hkv, hoc, hpw, hlen, hs, hlk, hdis, hM, h0⟩ := hL
  obtain ⟨n1, n2, n3⟩ := ds_nu_facts N
  have hνs : ds_nu N ≤ Nat.size N := ds_nu_le_size N
  have hsN : Nat.size N ≤ N := ds_size_le_self N
  have hpν : 2 ^ ds_nu N ≤ N + 1 := ds_pow_nu_le N
  have hνlt : ds_nu N < 2 ^ ds_nu N := Nat.lt_two_pow_self
  set ν := ds_nu N with hν
  set x : DE W := (A.v dKEY, A.v dIN) with hx
  have hab' : ∀ i e, e ∈ L i → e.1 ≠ x.1 := hab
  have hloop := ds_loop_gen (O := O) dU (ds_iprog I) ν (fun k => 760 * 2 ^ k + 136)
    (ds_CInv I A N L x)
    (fun k B hk (hB : ds_CInv I A N L x k B) => by
      rw [hB.2.2.1]
      by_cases hk' : k < ν
      · rw [if_pos (n1 k hk'), ds_toInt_ofInt hw (by omega) (by omega)]; simp [hk']
      · have : k = ν := by omega
        subst this; rw [n2, ds_toInt_ofInt hw (by push_cast; omega) (by push_cast; omega)]; simp)
    (fun k hk B hB => ds_cstep g A M N L x hL0 hw k hk B hB)
  have e : 2 ^ ν - 1 + 1 = 2 ^ ν := Nat.sub_add_cancel Nat.one_le_two_pow
  have kf := ds_kv_f g
  have kf' := ds_kv_f' g
  rw [ds_dinsert_eq]
  refine (Runs.seqs_cons' (ds_setc dONE 1 A) fun P1 f1 =>
    Runs.seqs_cons' (ds_setc dT 0 P1) fun P2 f2 =>
    Runs.seqs_cons' (ds_asetI I.bk dT dKEY P2 hw (k := 0) (by omega) (by subst f1 f2; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))))
      fun P3 f3 =>
    Runs.seqs_cons' (ds_asetI I.bv dT dIN P3 hw (k := 0) (by omega)
      (by subst f1 f2 f3; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun P4 f4 =>
    Runs.seqs_cons' (ds_setc dI 0 P4) fun P5 f5 =>
    Runs.seqs_cons' (ds_agetI dO I.oc dI P5 hw (k := 0) (by omega)
      (by subst f1 f2 f3 f4 f5; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring))))) fun P6 f6 =>
    Runs.seqs_cons' (ds_setc dU 0 P6) fun P7 f7 =>
    Runs.seqs_cons' (ds_sub dU dU dO P7) fun P8 f8 =>
    Runs.seqs_cons' (c2 := 130 * 2 ^ ν + 50 + (30 + 75)) (hloop P8 ?_) fun Bq hq => ?_).mono ?_
    (fun _ h => h)
  ·
    subst f8 f7 f6 f5 f4 f3 f2 f1
    refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, fun i => ?_, fun u a1 a2 a3 a4 a5 => ?_⟩
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; (((try simp only [ds_ofNat_int, ds_one', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, hoc 0]
      by_cases hb : N.testBit 0 = true
      · simp only [hb, if_true]; (((try simp only [ds_ofNat_int, ds_one', ds_zero', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
      · simp only [hb, if_false, Bool.false_eq_true]; (((try simp only [ds_ofNat_int, ds_one', ds_zero', ds_ofInt_add, ds_ofInt_sub, ds_ofInt_neg]) <;> try (apply ds_oi; push_cast; try ring)))
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
    · have : j = 0 := by simpa using hj
      subst this
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
      simp [ds_casc, x]
    · simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]; simp
    · funext l; simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, a2, a3]
  ·
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
    have hp := ds_place_spec (O := O) g Bq (m := 2 ^ ν - 1) (i := ν) hw (by omega) (by omega) q2 q1
      (by rw [e, q7 I.pw g.oc_pw.symm g.pw_bk g.pw_bv g.pw_ck g.pw_cv, hpw ν hνs, ds_ofNat_int])
    rw [e] at hp
    refine Runs.seqs_cons' hp fun B10 h10 => ?_
    obtain ⟨plk, plv, pfv, parr, pe⟩ := h10
    have r1 : B10.v dI = BitVec.ofInt W (ν : ℤ) := by
      rw [pfv dI (ds_nm_place I dI (by decide)), q2]
    have r2 : B10.v dONE = BitVec.ofInt W 1 := by
      rw [pfv dONE (ds_nm_place I dONE (by decide)), q1]
    have r3 : B10.v I.kv = BitVec.ofNat W (Nat.size N) := by
      have := g.kv
      rw [pfv I.kv (ds_nm_place I I.kv (by omega)), q4, hkv]
    refine Runs.seqs_cons' (ds_asetI I.oc dI dONE B10 hw (k := ν) (by omega) r1) fun B11 e11 => ?_
    subst e11
    refine (ds_tail g _ hw (s := Nat.size N) (ν := ν) (by omega) hνs (by simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, r1])
      (by simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, r3]) (by simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, r2])
      (fun i hi => by
        simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false]
        rw [parr I.pw g.lk_pw.symm g.lv_pw.symm, q7 I.pw g.oc_pw.symm g.pw_bk g.pw_bv g.pw_ck g.pw_cv,
          hpw i hi])).mono le_rfl (fun A' ⟨t1, t2, t3⟩ => ⟨_, ds_final A A' M N L x hL0 hab' ?_ ?_ ?_ ?_ ?_⟩)
    · rw [t1, ds_size_succ]
      by_cases hν' : ν = Nat.size N
      · rw [if_pos hν', if_pos hν', show ds_nu N = Nat.size N from hν']
      · rw [if_neg hν', if_neg hν']
    · intro i hi
      apply t2
      rw [ds_size_succ] at hi
      by_cases hν' : ν = Nat.size N
      · rw [if_pos hν'] at hi ⊢; omega
      · rw [if_neg hν'] at hi ⊢; exact hi
    · intro i
      rw [t3 I.oc g.oc_pw]
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, r2]
      by_cases hiν : i = ν
      · subst hiν; rw [← hν]; simp
      · rw [if_neg hiν, parr I.oc g.lk_oc.symm g.lv_oc.symm, q6 i]
        by_cases h' : i < ν
        · rw [if_pos h', if_pos h']
        · rw [if_neg h', if_neg h', if_neg hiν]
    · intro l
      rw [t3 I.lk g.lk_pw]
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, plk l]
      split_ifs with h
      · exact ((q5 (l - (2 ^ ν - 1)) (by omega)).1)
      · exact q7 I.lk g.lk_oc g.lk_bk g.lk_bv g.lk_ck g.lk_cv ▸ rfl
    · intro l
      rw [t3 I.lv g.lv_pw]
      simp (config := {decide := true}) only [St.setv_v, St.setv_a, St.setv_e, St.seta_v, St.seta_e, St.seta_a, ds_kv_f g, ds_kv_f' g, g.lk_lv, g.lk_oc, g.lk_pw, g.lk_bk, g.lk_bv, g.lk_ck, g.lk_cv, g.lv_oc, g.lv_pw, g.lv_bk, g.lv_bv, g.lv_ck, g.lv_cv, g.oc_pw, g.oc_bk, g.oc_bv, g.oc_ck, g.oc_cv, g.pw_bk, g.pw_bv, g.pw_ck, g.pw_cv, g.bk_bv, g.bk_ck, g.bk_cv, g.bv_ck, g.bv_cv, g.ck_cv, g.lk_lv.symm, g.lk_oc.symm, g.lk_pw.symm, g.lk_bk.symm, g.lk_bv.symm, g.lk_ck.symm, g.lk_cv.symm, g.lv_oc.symm, g.lv_pw.symm, g.lv_bk.symm, g.lv_bv.symm, g.lv_ck.symm, g.lv_cv.symm, g.oc_pw.symm, g.oc_bk.symm, g.oc_bv.symm, g.oc_ck.symm, g.oc_cv.symm, g.pw_bk.symm, g.pw_bv.symm, g.pw_ck.symm, g.pw_cv.symm, g.bk_bv.symm, g.bk_ck.symm, g.bk_cv.symm, g.bv_ck.symm, g.bv_cv.symm, g.ck_cv.symm, if_true, if_false, true_and, and_true, false_and, and_false, plv l]
      split_ifs with h
      · exact ((q5 (l - (2 ^ ν - 1)) (by omega)).2)
      · exact q7 I.lv g.lv_oc g.lv_bk g.lv_bv g.lv_ck g.lv_cv ▸ rfl
  ·
    have hgeom := ds_geom ν
    simp only [cC_0, cC_1, cIns, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    nlinarith

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem ds_wv_dinsert (I : DI) (y : Fin NV) (hy : y ∈ ds_wv (dinsert I)) :
    (2 ≤ y.val ∧ y.val < 23) ∨ y = I.kv := by
  simp only [dinsert, dmerge, dcopyCB, dplace, takeL, takeB, ltS, seqs, ds_wv, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, List.append_nil, or_false] at hy
  by_cases hk : y = I.kv
  · exact Or.inr hk
  · left; simp only [hk, or_false] at hy
    simp only [dI, dC2, dP, dQ, dR, dS, dB, dT, dX, dY, dLT, dD, dO, dONE, dU, dV, Fin.ext_iff,
      NV] at hy
    omega

theorem ds_wa_dinsert (I : DI) (u : Fin NA) (hu : u ∈ ds_wa (dinsert I)) : u ∈ I.arrs := by
  simp only [dinsert, dmerge, dcopyCB, dplace, takeL, takeB, ltS, seqs, ds_wa, List.mem_append,
    List.mem_cons, List.mem_nil_iff, List.nil_append, List.append_nil, or_false] at hu
  simp only [DI.arrs, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

theorem ds_we_dinsert (I : DI) : ds_we (dinsert I) = false := by
  simp [dinsert, dmerge, dcopyCB, dplace, takeL, takeB, ltS, seqs, ds_we]

theorem dset_spec_of (hg : DGetSpecX) : DSetSpec := by
  intro W O I hI A M N hD hw
  have hw4 : Win W (4 * N + 4) := ds_win_mono hw (by omega)
  have g := ds_good hI
  obtain ⟨t1, A1, E1, ⟨hD1, hval, hF, hfound, habs⟩, ht1⟩ := hg W O I hI A M N hD hw4
  obtain ⟨fv, fa, fe, fK, fIN⟩ := hF
  have hget : Runs O (dget I) A (cGet * (Nat.size N + 1) ^ 2) (· = A1) := ⟨t1, A1, E1, rfl, ht1⟩
  unfold dset
  by_cases hc : (A1.v dFND).toInt < 0
  · obtain ⟨p, hp, hpN, hDp⟩ := hfound hc
    refine ⟨N, le_rfl, by omega, ?_⟩
    refine (Runs.seqs_cons' hget fun A1' e => ?_).mono (c := cGet * (Nat.size N + 1) ^ 2 + 31)
      (by simp) (fun _ h => h)
    subst e
    refine Runs.seqs_one (Runs.iteT' hc ?_)
    refine (ds_aset I.lv dPOS dIN A1' hw (k := p) (by omega) hp).mono le_rfl
      (fun A' (e : A' = _) => ?_)
    subst e
    refine ⟨?_, fun y h1 h2 => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
    · rw [← fIN]; exact hDp _
    · simp only [St.seta_v]; exact fv y h1 h2
    · have : t ≠ I.lv := fun h => ht (by simp [DI.arrs, h])
      rw [St.seta_a_ne _ _ _ this]; exact fa t ht
    · simp only [St.seta_e]; exact fe
    · simp only [St.seta_v]; exact fK
    · simp only [St.seta_v]; exact fIN
  · obtain ⟨L, hL, hab⟩ := habs hc
    have hab' : ∀ i e, e ∈ L i → e.1 ≠ A1.v dKEY := by rw [fK]; exact hab
    have hins := ds_insert_spec (O := O) hI A1 M N L hL hab' hw
    refine ⟨N + 1, by omega, le_rfl, ?_⟩
    refine (Runs.seqs_cons' (c2 := cIns * 2 ^ ds_nu N + 45 + 5) hget fun A1' e => ?_).mono ?_
      (fun _ h => h)
    · subst e
      refine Runs.seqs_one (Runs.iteF' hc ?_)
      refine (Runs.frame hins).mono le_rfl (fun A' ⟨hD', f1, f2, f3⟩ => ?_)
      rw [fK, fIN] at hD'
      have nK : dKEY ∉ ds_wv (dinsert I) := fun hy => by
        rcases ds_wv_dinsert I _ hy with h | h
        · simp [dKEY] at h
        · exact ds_kv_ne g dKEY (by decide) h
      have nI : dIN ∉ ds_wv (dinsert I) := fun hy => by
        rcases ds_wv_dinsert I _ hy with h | h
        · simp [dIN] at h
        · exact ds_kv_ne g dIN (by decide) h
      refine ⟨hD', fun y h1 h2 => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
      · have ny : y ∉ ds_wv (dinsert I) := fun hy => by
          rcases ds_wv_dinsert I _ hy with h | h
          · omega
          · exact h2 h
        rw [f1 y ny, fv y h1 h2]
      · rw [f2 t (fun ht' => ht (ds_wa_dinsert I t ht')), fa t ht]
      · rw [f3 (ds_we_dinsert I), fe]
      · rw [f1 dKEY nK, fK]
      · rw [f1 dIN nI, fIN]
    · rw [ds_isum_succ]
      simp only [Nat.add_sub_cancel_left]
      omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV
theorem dget_specX_stub : DGetSpecX := dget_specX
theorem dset_spec_stub : DSetSpec := dset_spec_of dget_specX
theorem dreset_spec_stub : DResetSpec := dreset_spec
theorem isum_le_stub (N : ℕ) : isum N ≤ N * (Nat.size N + 1) := isum_le N
end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def vPC  : Fin NV := 32
def vRUN : Fin NV := 33
def vDIS : Fin NV := 34
def vE   : Fin NV := 35
def vA   : Fin NV := 36
def vB   : Fin NV := 37
def vX   : Fin NV := 38
def vONE : Fin NV := 39
def vQB  : Fin NV := 40
def vBASE : Fin NV := 41
def vRB  : Fin NV := 42
def vCNT : Fin NV := 43
def vNN  : Fin NV := 44
def vOFF : Fin NV := 45
def vADR : Fin NV := 46
def vEP  : Fin NV := 47
def vAB  : Fin NV := 48
def vC   : Fin NV := 49
def vT   : Fin NV := 50
def vZ   : Fin NV := 51
def vF   : Fin NV := 52
def vG   : Fin NV := 53
def vH   : Fin NV := 54
def vK   : Fin NV := 55

def vget (key dst : Fin NV) : HS := seqs [.mov dKEY key, dget I0, .mov dst dVAL]

def vset (key val : Fin NV) : HS := seqs [.mov dKEY key, .mov dIN val, dset I0]

def vaddrS (base off : Fin NV) : HS :=
  seqs [ .add vADR base off,
         .setc vF 0,
         .ite base .skip (.ite vADR (.setc vF (-1)) .skip) ]

def vreadX (base off dst : Fin NV) : HS :=
  seqs [ vaddrS base off, .mov dKEY vADR,
         .ite vF (dget I1) (dget I0),
         .mov dst dVAL ]

def vwriteX (base off val : Fin NV) : HS :=
  seqs [ vaddrS base off, .mov dKEY vADR, .mov dIN val,
         .ite vF (dset I1) (dset I0) ]

def qword : HS :=
  seqs [ vreadX vBASE vOFF vX, .eset vEP vX, .add vEP vEP vONE, .add vOFF vOFF vONE ]

def flowBlock (req resp : ℤ) : HS :=
  seqs [ .setc vA req, vget vA vBASE,
         .setc vA resp, vget vA vRB,
         .mov vEP vQB, .setc vOFF 0,
         qword, qword, qword, qword,
         .add vT vQB vONE, .eget vCNT vT,
         .eget vNN vQB,
         .setc vC 0, .sub vC vC vCNT,
         .loop vC (seqs [ qword, qword, qword, .add vC vC vONE ]),
         .mov vAB vEP,
         .flow vQB vAB,

         .setc vOFF 0, .mov vEP vAB,
         .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
         .loop vC (seqs [ .eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE,
                          .add vOFF vOFF vONE, .add vC vC vONE ]),

         .setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
         .loop vC (seqs [ .eset vT vZ, .add vT vT vONE, .add vC vC vONE ]),
         .add vPC vPC vONE ]

def block : WordInstruction → HS
  | .scalar (.one a) => seqs [.setc vA a, .setc vX 1, vset vA vX, .add vPC vPC vONE]
  | .scalar (.add a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .add vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.sub a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .sub vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.mul a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .mul vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.load a b) => seqs [.setc vA b, vget vA vB, vget vB vX,
      .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.store a b) => seqs [.setc vA a, vget vA vB, .setc vA b, vget vA vX,
      vset vB vX, .add vPC vPC vONE]
  | .scalar (.bltz a target) => seqs [.setc vA a, vget vA vX,
      .ite vX (.setc vPC target) (.add vPC vPC vONE)]
  | .scalar .accept => .setc vRUN 0
  | .scalar .reject => .skip
  | .flow req resp => flowBlock req resp

def chain : List WordInstruction → HS
  | [] => .skip
  | ins :: rest => .seq (.sub vE vDIS vONE) (.ite vE (block ins) (.seq (.mov vDIS vE) (chain rest)))

def vmLoop (P : WordProgram) : HS := .loop vRUN (.seq (.mov vDIS vPC) (chain P))

variable {W : ℕ}

def VMem (W : ℕ) (M0 M1 : BitVec W → BitVec W) (a : ℤ) : BitVec W :=
  if -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) then M0 (BitVec.ofInt W a)
  else if 2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) + 2 ^ (W - 2) then M1 (BitVec.ofInt W a)
  else 0

def VRel (A : St W) (mP : ℤ → BitVec W) (pc N0 N1 : ℕ) : Prop :=
  ∃ M0 M1 : BitVec W → BitVec W,
    DInv I0 A M0 N0 ∧ DInv I1 A M1 N1 ∧ (∀ a, mP a = VMem W M0 M1 a) ∧
    A.v vPC = BitVec.ofNat W pc ∧ A.v vRUN = BitVec.ofInt W (-1) ∧ A.v vONE = 1 ∧
    0 ≤ (A.v vQB).toInt ∧ ∀ j, (A.v vQB).toInt.toNat ≤ j → A.e j = 0

def VFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
  (∀ t : Fin NA, 16 ≤ t.val → A'.a t = A.a t) ∧ A'.e = A.e ∧ A'.v vQB = A.v vQB

def VBound (W N QB : ℕ) : Prop := Win W (8 * N + 8) ∧ QB + 8 * N + 8 < 2 ^ (W - 3)

def cFlow : ℕ := 4 * cGet + 1000

def FlowBlockSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (req resp : ℤ),
    -2 ^ (W - 1) ≤ req → req < 2 ^ (W - 1) → -2 ^ (W - 1) ≤ resp → resp < 2 ^ (W - 1) →
    ∀ (A : St W) (mP : ℤ → BitVec W) (pc N0 N1 : ℕ), VRel A mP pc N0 N1 →
      (readQuery mP req).Valid →
      VBound W (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
        2 * (readQuery mP req).graph.n)) (A.v vQB).toInt.toNat →
      ∃ N0' N1' t A', N0 ≤ N0' ∧ N1 ≤ N1' ∧
        N0' + N1' ≤ N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
          2 * (readQuery mP req).graph.n) ∧
        HExec O (flowBlock req resp) A t [readQuery mP req] A' ∧
        VRel A' (writeAnswer mP (mP resp).toInt (readQuery mP req) (O (readQuery mP req)))
          (pc + 1) N0' N1' ∧ VFrame A A' ∧
        t ≤ cC req + cC resp + cFlow * (4 + 4 * (readQuery mP req).graph.arcs.length +
          2 * (readQuery mP req).graph.n) *
          (Nat.size (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
            2 * (readQuery mP req).graph.n)) + 2) ^ 2 +
          cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_two_pow (hW : 1 ≤ W) : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem vf_toInt_ofInt {z : ℤ} (h1 : -2 ^ (W - 1) ≤ z) (h2 : z < 2 ^ (W - 1)) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_ofInt_inj {a x : ℤ} (h : BitVec.ofInt W a = BitVec.ofInt W x) (hd : |a - x| < 2 ^ W) :
    a = x := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at h2
  have hp : (0 : ℤ) < ((2 ^ W : ℕ) : ℤ) := by positivity
  have e1 := Int.emod_nonneg a hp.ne'
  have e2 := Int.emod_nonneg x hp.ne'
  have heq : a % ((2 ^ W : ℕ) : ℤ) = x % ((2 ^ W : ℕ) : ℤ) := by omega
  have hdvd : ((2 ^ W : ℕ) : ℤ) ∣ x - a := Int.ModEq.dvd (n := ((2 ^ W : ℕ) : ℤ)) heq
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_sub_comm]; push_cast; exact hd)
  omega

def vfR0 (W : ℕ) (a : ℤ) : Prop := -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)
def vfR1 (W : ℕ) (a : ℤ) : Prop := 2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) + 2 ^ (W - 2)

theorem vf_vmem_upd0 (hW : 2 ≤ W) {a : ℤ} (ha : vfR0 W a) (v : BitVec W)
    (M0 M1 : BitVec W → BitVec W) :
    VMem W (Function.update M0 (BitVec.ofInt W a) v) M1 = Function.update (VMem W M0 M1) a v := by
  funext x
  unfold vfR0 at ha
  have h2 := vf_two_pow (W := W) (by omega)
  rw [Function.update_apply]
  by_cases hxa : x = a
  · subst hxa; unfold VMem; rw [if_pos ha, if_pos rfl]; simp
  · rw [if_neg hxa]; unfold VMem
    by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
    · rw [if_pos hx, if_pos hx, Function.update_apply, if_neg]
      intro he; exact hxa (vf_ofInt_inj he (by rw [abs_lt]; constructor <;> omega))
    · rw [if_neg hx, if_neg hx]

theorem vf_vmem_upd1 (hW : 2 ≤ W) {a : ℤ} (ha : vfR1 W a) (v : BitVec W)
    (M0 M1 : BitVec W → BitVec W) :
    VMem W M0 (Function.update M1 (BitVec.ofInt W a) v) = Function.update (VMem W M0 M1) a v := by
  funext x
  unfold vfR1 at ha
  have h2 := vf_two_pow (W := W) (by omega)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  rw [Function.update_apply]
  by_cases hxa : x = a
  · subst hxa; unfold VMem; rw [if_neg (by omega), if_pos ha, if_pos rfl]; simp
  · rw [if_neg hxa]; unfold VMem
    by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx]
      by_cases hx1 : 2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1) + 2 ^ (W - 2)
      · rw [if_pos hx1, if_pos hx1, Function.update_apply, if_neg]
        intro he; exact hxa (vf_ofInt_inj he (by rw [abs_lt]; constructor <;> omega))
      · rw [if_neg hx1, if_neg hx1]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_toInt_add {x y : BitVec W} (hW : 1 ≤ W) (h1 : -2 ^ (W - 1) ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 2 ^ (W - 1)) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]; have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_sub {x y : BitVec W} (hW : 1 ≤ W) (h1 : -2 ^ (W - 1) ≤ x.toInt - y.toInt)
    (h2 : x.toInt - y.toInt < 2 ^ (W - 1)) : (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]; have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_ofInt_hi {z : ℤ} (h1 : 2 ^ (W - 1) ≤ z) (h2 : z < 2 ^ W) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z - 2 ^ W := by
  rw [BitVec.toInt_ofInt]
  have := vf_two_pow hW
  have e := Int.sub_bmod_right z (2 ^ W)
  rw [← e]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_one (hW : 2 ≤ W) : (1 : BitVec W).toInt = 1 := BitVec.toInt_one (by omega)

theorem vf_toNat_eq {x : BitVec W} (h : 0 ≤ x.toInt) : (x.toNat : ℤ) = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have h3 : (x.toNat : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast x.isLt
  split_ifs at h ⊢ with h1
  · rfl
  · omega

def vfRC (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (tr : List IntegerQuery)
    (P : ℕ → St W → Prop) : Prop :=
  ∃ t A', HExec O s A t tr A' ∧ P t A'

theorem vfRC.seq {s1 s2 : HS} {A : St W} {tr1 tr2 : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A tr1 P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 tr2 (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A (tr1 ++ tr2) P := by
  obtain ⟨t1, A1, E1, p1⟩ := h1
  obtain ⟨t2, A2, E2, p2⟩ := h2 t1 A1 p1
  exact ⟨t1 + t2, A2, HExec.seq _ _ _ _ _ _ _ _ _ E1 E2, p2⟩

theorem vfRC.seq0 {s1 s2 : HS} {A : St W} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A [] P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 [] (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A [] P := by
  have := vfRC.seq h1 h2; rwa [List.nil_append] at this

theorem vfRC.mono {s : HS} {A : St W} {tr : List IntegerQuery} {P P' : ℕ → St W → Prop}
    (h : vfRC O s A tr P) (hP : ∀ t A', P t A' → P' t A') : vfRC O s A tr P' := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t, A', E, hP _ _ p⟩

theorem vfRC.of_runs {s : HS} {A : St W} {c : ℕ} {P : St W → Prop} (h : Runs O s A c P) :
    vfRC O s A [] (fun t A' => P A' ∧ t ≤ c) := by
  obtain ⟨t, A', E, p, ht⟩ := h; exact ⟨t, A', E, p, ht⟩

theorem vfRC.prim {s : HS} {A A' : St W} {t : ℕ} {tr : List IntegerQuery} {P : ℕ → St W → Prop}
    (h : HExec O s A t tr A') (hp : P t A') : vfRC O s A tr P := ⟨t, A', h, hp⟩

theorem vfRC.iteT {c : Fin NV} {a b : HS} {A : St W} {tr : List IntegerQuery}
    {P : ℕ → St W → Prop} (hc : (A.v c).toInt < 0) (h : vfRC O a A tr (fun t A' => P (t + 1) A')) :
    vfRC O (.ite c a b) A tr P := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p⟩

theorem vfRC.iteF {c : Fin NV} {a b : HS} {A : St W} {tr : List IntegerQuery}
    {P : ℕ → St W → Prop} (hc : ¬ (A.v c).toInt < 0) (h : vfRC O b A tr (fun t A' => P (t + 5) A')) :
    vfRC O (.ite c a b) A tr P := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p⟩

theorem vfRC.step {s s2 : HS} {A A' : St W} {t : ℕ} {P : ℕ → St W → Prop}
    (h : HExec O s A t [] A') (h2 : vfRC O s2 A' [] (fun t2 A2 => P (t + t2) A2)) :
    vfRC O (.seq s s2) A [] P := by
  obtain ⟨t2, A2, E, p⟩ := h2; exact ⟨t + t2, A2, HExec.seq0 h E, p⟩

theorem vf_setv_setv (A : St W) (x : Fin NV) (a b : BitVec W) :
    (A.setv x a).setv x b = A.setv x b := by
  simp [St.setv]

theorem vfRC.skip {A : St W} {P : ℕ → St W → Prop} (h : P 0 A) : vfRC O .skip A [] P :=
  ⟨0, A, HExec.skip A, h⟩

theorem vf_loop (c : Fin NV) (body : HS) (N : ℕ) (Inv : ℕ → ℕ → St W → Prop)
    (hc : ∀ k t A, k ≤ N → Inv k t A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ t A, Inv k t A →
      vfRC O body A [] (fun t' A' => Inv (k + 1) (t + t' + 5) A')) :
    ∀ t A, Inv 0 t A →
      vfRC O (.loop c body) A [] (fun t' A' => ∃ s, Inv N s A' ∧ t + t' = s + 5) := by
  suffices H : ∀ j k, k + j = N → ∀ t A, Inv k t A →
      vfRC O (.loop c body) A [] (fun t' A' => ∃ s, Inv N s A' ∧ t + t' = s + 5) by
    intro t A h; exact H N 0 (by omega) t A h
  intro j
  induction j with
  | zero =>
    intro k hk t A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, HExec.loopF _ _ _ ?_, t, h, rfl⟩
    rw [hc k t A le_rfl h]; simp
  | succ j ih =>
    intro k hk t A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1⟩ := hstep k hlt t A h
    obtain ⟨t2, A2, E2, s, p2, hs⟩ := ih (k + 1) (by omega) _ A1 p1
    refine ⟨t1 + 5 + t2, A2, ?_, s, p2, by omega⟩
    have := HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] (by rw [hc k t A hlt.le h]; omega) E1 E2
    simpa using this

def vfKeep (A1 A : St W) (S : List (Fin NV)) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x.val ≠ 28 → x.val ≠ 29 → x ∉ S → A.v x = A1.v x) ∧
  (∀ t : Fin NA, 16 ≤ t.val → A.a t = A1.a t)

theorem vfKeep.refl (A : St W) (S : List (Fin NV)) : vfKeep A A S :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem vfKeep.trans {A1 A2 A3 : St W} {S : List (Fin NV)} (h1 : vfKeep A1 A2 S)
    (h2 : vfKeep A2 A3 S) : vfKeep A1 A3 S :=
  ⟨fun x a b c d => (h2.1 x a b c d).trans (h1.1 x a b c d),
   fun t a => (h2.2 t a).trans (h1.2 t a)⟩

theorem vfKeep.mono {A1 A : St W} {S S' : List (Fin NV)} (h : vfKeep A1 A S)
    (hS : ∀ x, x ∈ S → x ∈ S') : vfKeep A1 A S' :=
  ⟨fun x a b c d => h.1 x a b c (fun hx => d (hS x hx)), h.2⟩

theorem vfKeep.setv {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (x : Fin NV)
    (w : BitVec W) (hx : x ∈ S ∨ x.val < 23) : vfKeep A1 (A.setv x w) S := by
  refine ⟨fun y a b c d => ?_, h.2⟩
  have : y ≠ x := by rintro rfl; rcases hx with hx | hx; exact d hx; omega
  rw [St.setv_v, if_neg this]; exact h.1 y a b c d

theorem vfKeep.sete {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (n : ℕ)
    (w : BitVec W) : vfKeep A1 (A.sete n w) S := h

theorem vfKeep.dframe {A1 A A' : St W} {S : List (Fin NV)} {I : DI} (h : vfKeep A1 A S)
    (hI : I = I0 ∨ I = I1) (hd : DFrame I A A') : vfKeep A1 A' S := by
  refine ⟨fun x a b c d => ?_, fun t ht => ?_⟩
  · rw [hd.1 x a (by rcases hI with rfl | rfl <;> exact fun he => by subst he; simp_all [I0, I1])]
    exact h.1 x a b c d
  · rw [hd.2.1 t (by
      have h0 : ∀ t : Fin NA, 16 ≤ t.val → t ∉ I0.arrs := by decide
      have h1 : ∀ t : Fin NA, 16 ≤ t.val → t ∉ I1.arrs := by decide
      rcases hI with rfl | rfl; exact h0 t ht; exact h1 t ht)]
    exact h.2 t ht

theorem vf_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hv : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hoc : A'.a I.oc = A.a I.oc := ha _ (by simp [DI.arrs])
  have hpw : A'.a I.pw = A.a I.pw := ha _ (by simp [DI.arrs])
  have hlk : A'.a I.lk = A.a I.lk := ha _ (by simp [DI.arrs])
  have hlv : A'.a I.lv = A.a I.lv := ha _ (by simp [DI.arrs])
  exact ⟨L, by rw [hv]; exact h1, by rw [hoc]; exact h2, by rw [hpw]; exact h3, h4, h5,
    by rw [hlk, hlv]; exact h6, h7, h8, h9⟩

def vfDS (A : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ) : Prop :=
  DInv I0 A M0 N0 ∧ DInv I1 A M1 N1

theorem vfDS.congr {A A' : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (h28 : A'.v I0.kv = A.v I0.kv) (h29 : A'.v I1.kv = A.v I1.kv)
    (ha : ∀ t : Fin NA, t.val < 16 → A'.a t = A.a t) : vfDS A' M0 M1 N0 N1 := by
  have a0 : ∀ t ∈ I0.arrs, t.val < 16 := by decide
  have a1 : ∀ t ∈ I1.arrs, t.val < 16 := by decide
  exact ⟨vf_dinv_congr h.1 h28 (fun t ht => ha t (a0 t ht)),
    vf_dinv_congr h.2 h29 (fun t ht => ha t (a1 t ht))⟩

theorem vfDS.setv {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (x : Fin NV) (w : BitVec W) (h1 : x.val ≠ 28) (h2 : x.val ≠ 29) :
    vfDS (A.setv x w) M0 M1 N0 N1 := by
  refine h.congr ?_ ?_ (fun _ _ => rfl)
  · rw [St.setv_v, if_neg]; intro he; apply h1; rw [← he]; rfl
  · rw [St.setv_v, if_neg]; intro he; apply h2; rw [← he]; rfl

theorem vfDS.sete {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (n : ℕ) (w : BitVec W) : vfDS (A.sete n w) M0 M1 N0 N1 :=
  h.congr rfl rfl (fun _ _ => rfl)

theorem vf_dget0 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N0 + 4)) :
    Runs O (dget I0) A (cGet * (Nat.size N0 + 1) ^ 2)
      (fun A' => vfDS A' M0 M1 N0 N1 ∧ A'.v dVAL = M0 (A.v dKEY) ∧ DFrame I0 A A') := by
  refine Runs.mono (dget_specX_stub W O I0 I0_good A M0 N0 h.1 hw) le_rfl ?_
  rintro A' ⟨h1, h2, h3, -, -⟩
  have a : ∀ t ∈ I1.arrs, t ∉ I0.arrs := by decide
  exact ⟨⟨h1, vf_dinv_congr h.2 (h3.1 _ (by decide) (by decide))
    (fun t ht => h3.2.1 t (a t ht))⟩, h2, h3⟩

theorem vf_dget1 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N1 + 4)) :
    Runs O (dget I1) A (cGet * (Nat.size N1 + 1) ^ 2)
      (fun A' => vfDS A' M0 M1 N0 N1 ∧ A'.v dVAL = M1 (A.v dKEY) ∧ DFrame I1 A A') := by
  refine Runs.mono (dget_specX_stub W O I1 I1_good A M1 N1 h.2 hw) le_rfl ?_
  rintro A' ⟨h1, h2, h3, -, -⟩
  have a : ∀ t ∈ I0.arrs, t ∉ I1.arrs := by decide
  exact ⟨⟨vf_dinv_congr h.1 (h3.1 _ (by decide) (by decide))
    (fun t ht => h3.2.1 t (a t ht)), h1⟩, h2, h3⟩

theorem vf_dset0 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N', N0 ≤ N' ∧ N' ≤ N0 + 1 ∧
      Runs O (dset I0) A (cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N' - isum N0) + 50)
        (fun A' => vfDS A' (Function.update M0 (A.v dKEY) (A.v dIN)) M1 N' N1 ∧
          DFrame I0 A A') := by
  obtain ⟨N', h1, h2, hr⟩ := dset_spec_stub W O I0 I0_good A M0 N0 h.1 hw
  refine ⟨N', h1, h2, Runs.mono hr le_rfl ?_⟩
  rintro A' ⟨d1, d3⟩
  have a : ∀ t ∈ I1.arrs, t ∉ I0.arrs := by decide
  exact ⟨⟨d1, vf_dinv_congr h.2 (d3.1 _ (by decide) (by decide))
    (fun t ht => d3.2.1 t (a t ht))⟩, d3⟩

theorem vf_dset1 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N1 + 8)) :
    ∃ N', N1 ≤ N' ∧ N' ≤ N1 + 1 ∧
      Runs O (dset I1) A (cGet * (Nat.size N1 + 1) ^ 2 + cIns * (isum N' - isum N1) + 50)
        (fun A' => vfDS A' M0 (Function.update M1 (A.v dKEY) (A.v dIN)) N0 N' ∧
          DFrame I1 A A') := by
  obtain ⟨N', h1, h2, hr⟩ := dset_spec_stub W O I1 I1_good A M1 N1 h.2 hw
  refine ⟨N', h1, h2, Runs.mono hr le_rfl ?_⟩
  rintro A' ⟨d1, d3⟩
  have a : ∀ t ∈ I0.arrs, t ∉ I1.arrs := by decide
  exact ⟨⟨vf_dinv_congr h.1 (d3.1 _ (by decide) (by decide))
    (fun t ht => d3.2.1 t (a t ht)), d1⟩, d3⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_vaddrS (hW : 3 ≤ W) {base off : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (A : St W) {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vaddrS base off) A [] (fun t A' => t ≤ 20 ∧
      A' = (A.setv vADR (BitVec.ofInt W (b + o))).setv vF
        (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0)) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h2W := vf_two_pow (W := W) (by omega)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hsum : A.v base + A.v off = BitVec.ofInt W (b + o) := by
    rw [BitVec.ofInt_add, ← hb, ← ho, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hAF : vADR ≠ vF := by decide
  have hc0 := cC_0; have hcm := cC_m1
  unfold vaddrS
  simp only [seqs]
  by_cases hneg : b < 0
  · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
      (HExec.seq0 (HExec.iteT _ _ _ _ _ _ _ ?_ (HExec.skip _)) (HExec.skip _))), ?_, ?_⟩
    · simp [h1, h2, hb, hneg]
    · omega
    · rw [if_neg (by omega), hsum]
  · by_cases hov : 2 ^ (W - 1) ≤ b + o
    · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
        (HExec.seq0 (HExec.iteF _ _ _ _ _ _ _ ?_ (HExec.iteT _ _ _ _ _ _ _ ?_
          (HExec.setc vF (-1) _))) (HExec.skip _))), ?_, ?_⟩
      · simp [h1, h2, hb, hneg]
      · simp only [St.setv_v, if_neg hAF, ↓reduceIte, hsum]
        rw [vf_toInt_ofInt_hi hov (by omega) (by omega)]; omega
      · omega
      · rw [if_pos hov, vf_setv_setv, hsum]
    · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
        (HExec.seq0 (HExec.iteF _ _ _ _ _ _ _ ?_ (HExec.iteF _ _ _ _ _ _ _ ?_
          (HExec.skip _))) (HExec.skip _))), ?_, ?_⟩
      · simp [h1, h2, hb, hneg]
      · simp only [St.setv_v, if_neg hAF, ↓reduceIte, hsum]
        rw [vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
      · omega
      · rw [if_neg hov, hsum]

theorem vf_vmem_R0 (hW : 2 ≤ W) {a : ℤ} (h1 : -2 ^ (W - 1) ≤ a) (h2 : a < 2 ^ (W - 1))
    (M0 M1 : BitVec W → BitVec W) : VMem W M0 M1 a = M0 (BitVec.ofInt W a) := by
  unfold VMem; rw [if_pos ⟨h1, h2⟩]

theorem vf_vmem_R1 (hW : 2 ≤ W) {a : ℤ} (h1 : 2 ^ (W - 1) ≤ a)
    (h2 : a < 2 ^ (W - 1) + 2 ^ (W - 2))
    (M0 M1 : BitVec W → BitVec W) : VMem W M0 M1 a = M1 (BitVec.ofInt W a) := by
  unfold VMem; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem vf_vreadX (hW : 3 ≤ W) {base off dst : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (hd1 : 23 ≤ dst.val) (hd2 : dst.val ≠ 28) (hd3 : dst.val ≠ 29)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vreadX base off dst) A [] (fun t A' => t ≤ G + 40 ∧ vfDS A' M0 M1 N0 N1 ∧
      A'.v dst = VMem W M0 M1 (b + o) ∧ vfKeep A A' [dst, vADR, vF] ∧ A'.e = A.e) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  have hAF : vADR ≠ vF := by decide
  have hKF : dKEY ≠ vF := by decide
  have hKA : dKEY ≠ vADR := by decide
  unfold vreadX
  simp only [seqs]
  refine vfRC.seq0 (vf_vaddrS hW h1 h2 A hb ho ho0 ho1) ?_
  rintro t1 A1 ⟨ht1, hA1⟩
  have hA1v : A1.v vADR = BitVec.ofInt W (b + o) := by rw [hA1]; simp [hAF]
  have hA1f : A1.v vF =
      (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0) := by
    rw [hA1]; simp
  have hA1e : A1.e = A.e := by rw [hA1]; rfl
  have hds1 : vfDS A1 M0 M1 N0 N1 := by
    rw [hA1]; exact (hds.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)
  have hk1 : vfKeep A A1 [dst, vADR, vF] := by
    rw [hA1]
    exact ((vfKeep.refl A _).setv _ _ (Or.inl (by simp))).setv _ _ (Or.inl (by simp))
  refine vfRC.step (HExec.mov dKEY vADR A1) ?_
  have hds2 := hds1.setv dKEY (A1.v vADR) (by decide) (by decide)
  have hk2 := hk1.setv dKEY (A1.v vADR) (Or.inr (by decide))
  have hkey : (A1.setv dKEY (A1.v vADR)).v dKEY = BitVec.ofInt W (b + o) := by
    simp [hA1v]
  by_cases hov : 2 ^ (W - 1) ≤ b + o
  · have hc : ((A1.setv dKEY (A1.v vADR)).v vF).toInt < 0 := by
      simp only [St.setv_v, if_neg hKF.symm, hA1f, if_pos hov]
      rw [vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 M1 N0 N1 ∧
        A'.v dVAL = M1 ((A1.setv dKEY (A1.v vADR)).v dKEY)
        ∧ DFrame I1 (A1.setv dKEY (A1.v vADR)) A') ∧ t ≤ G + 1) (vfRC.iteT hc ?_) ?_
    · exact (vfRC.of_runs (vf_dget1 (O := O) hds2 hw1)).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
    refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
    refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_, (hk2.dframe (Or.inr rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
    · simp only [St.setv_v, ↓reduceIte, hval, hkey, hA1v]
      rw [vf_vmem_R1 (by omega) hov (by omega)]
    · simp only [St.setv_e]; rw [hfr.2.2.1]; exact hA1e
  · have hc : ¬ ((A1.setv dKEY (A1.v vADR)).v vF).toInt < 0 := by
      simp only [St.setv_v, if_neg hKF.symm, hA1f, if_neg hov]
      simp
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 M1 N0 N1 ∧
        A'.v dVAL = M0 ((A1.setv dKEY (A1.v vADR)).v dKEY)
        ∧ DFrame I0 (A1.setv dKEY (A1.v vADR)) A') ∧ t ≤ G + 5) (vfRC.iteF hc ?_) ?_
    · exact (vfRC.of_runs (vf_dget0 (O := O) hds2 hw0)).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
    refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
    refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_, (hk2.dframe (Or.inl rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
    · simp only [St.setv_v, ↓reduceIte, hval, hkey, hA1v]
      rw [vf_vmem_R0 (by omega) (by omega) (by omega)]
    · simp only [St.setv_e]; rw [hfr.2.2.1]; exact hA1e

theorem vf_vwriteX (hW : 3 ≤ W) {base off val : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (hv0 : 23 ≤ val.val) (hv1 : val ≠ vADR) (hv2 : val ≠ vF)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 8)) (hw1 : Win W (4 * N1 + 8))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vwriteX base off val) A [] (fun t A' => ∃ N0' N1' : ℕ, ∃ M0' M1' : BitVec W → BitVec W,
      N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ N0 + N1 + 1 ∧ vfDS A' M0' M1' N0' N1' ∧
      VMem W M0' M1' = Function.update (VMem W M0 M1) (b + o) (A.v val) ∧
      vfKeep A A' [vADR, vF] ∧ A'.e = A.e ∧
      t ≤ G + 100 + cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  have hAF : vADR ≠ vF := by decide
  have hKF : dKEY ≠ vF := by decide
  have hIF : dIN ≠ vF := by decide
  have hIK : dIN ≠ dKEY := by decide
  have hvK : val ≠ dKEY := by intro h; subst h; revert hv0; decide
  unfold vwriteX
  simp only [seqs]
  refine vfRC.seq0 (vf_vaddrS hW h1 h2 A hb ho ho0 ho1) ?_
  rintro t1 A1 ⟨ht1, hA1⟩
  have hA1v : A1.v vADR = BitVec.ofInt W (b + o) := by rw [hA1]; simp [hAF]
  have hA1f : A1.v vF =
      (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0) := by
    rw [hA1]; simp
  have hA1val : A1.v val = A.v val := by rw [hA1]; simp [hv1, hv2]
  have hA1e : A1.e = A.e := by rw [hA1]; rfl
  have hds1 : vfDS A1 M0 M1 N0 N1 := by
    rw [hA1]; exact (hds.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)
  have hk1 : vfKeep A A1 [vADR, vF] := by
    rw [hA1]
    exact ((vfKeep.refl A _).setv _ _ (Or.inl (by simp))).setv _ _ (Or.inl (by simp))
  refine vfRC.step (HExec.mov dKEY vADR A1) ?_
  refine vfRC.step (HExec.mov dIN val _) ?_
  set A2 := (A1.setv dKEY (A1.v vADR)).setv dIN ((A1.setv dKEY (A1.v vADR)).v val) with hA2
  have hds2 : vfDS A2 M0 M1 N0 N1 :=
    (hds1.setv dKEY _ (by decide) (by decide)).setv dIN _ (by decide) (by decide)
  have hk2 : vfKeep A A2 [vADR, vF] :=
    (hk1.setv dKEY _ (Or.inr (by decide))).setv dIN _ (Or.inr (by decide))
  have hkey : A2.v dKEY = BitVec.ofInt W (b + o) := by simp [A2, hIK.symm, hA1v]
  have hin : A2.v dIN = A.v val := by simp [A2, hvK, hA1val]
  have hA2f : A2.v vF = A1.v vF := by simp [A2, hKF.symm, hIF.symm]
  have hA2e : A2.e = A.e := hA1e
  by_cases hov : 2 ^ (W - 1) ≤ b + o
  · have hc : (A2.v vF).toInt < 0 := by
      rw [hA2f, hA1f, if_pos hov, vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
    obtain ⟨N', hN1, hN2, hr⟩ := vf_dset1 (O := O) hds2 hw1
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 (Function.update M1 (A2.v dKEY) (A2.v dIN))
        N0 N' ∧ DFrame I1 A2 A') ∧
        t ≤ cGet * (Nat.size N1 + 1) ^ 2 + cIns * (isum N' - isum N1) + 50 + 1)
      (vfRC.iteT hc ?_) ?_
    · exact (vfRC.of_runs hr).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hfr⟩, ht3⟩
    refine vfRC.skip ⟨N0, N', M0, Function.update M1 (A2.v dKEY) (A2.v dIN), le_rfl, hN1,
      by omega, hds3, ?_, hk2.dframe (Or.inr rfl) hfr, by rw [hfr.2.2.1, hA2e], ?_⟩
    · rw [hkey, hin]; exact vf_vmem_upd1 (by omega) ⟨hov, by omega⟩ _ _ _
    · simp only [Nat.sub_self, zero_add]; omega
  · have hc : ¬ (A2.v vF).toInt < 0 := by
      rw [hA2f, hA1f, if_neg hov]; simp
    obtain ⟨N', hN1, hN2, hr⟩ := vf_dset0 (O := O) hds2 hw0
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' (Function.update M0 (A2.v dKEY) (A2.v dIN)) M1
        N' N1 ∧ DFrame I0 A2 A') ∧
        t ≤ cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N' - isum N0) + 50 + 5)
      (vfRC.iteF hc ?_) ?_
    · exact (vfRC.of_runs hr).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hfr⟩, ht3⟩
    refine vfRC.skip ⟨N', N1, Function.update M0 (A2.v dKEY) (A2.v dIN), M1, hN1, le_rfl,
      by omega, hds3, ?_, hk2.dframe (Or.inl rfl) hfr, by rw [hfr.2.2.1, hA2e], ?_⟩
    · rw [hkey, hin]; exact vf_vmem_upd0 (by omega) ⟨by omega, by omega⟩ _ _ _
    · simp only [Nat.sub_self, add_zero]; omega

theorem vf_vget {key dst : Fin NV} (hd1 : 23 ≤ dst.val) (hd2 : dst.val ≠ 28) (hd3 : dst.val ≠ 29)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) :
    vfRC O (vget key dst) A [] (fun t A' => t ≤ G + 10 ∧ vfDS A' M0 M1 N0 N1 ∧
      A'.v dst = M0 (A.v key) ∧ vfKeep A A' [dst] ∧ A'.e = A.e) := by
  unfold vget
  simp only [seqs]
  refine vfRC.step (HExec.mov dKEY key A) ?_
  have hds1 := hds.setv dKEY (A.v key) (by decide) (by decide)
  refine vfRC.seq0 ((vfRC.of_runs (vf_dget0 (O := O) hds1 hw0))) ?_
  rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
  refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
  refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_,
    (((vfKeep.refl A _).setv dKEY _ (Or.inr (by decide))).dframe (Or.inl rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
  · simp [hval]
  · simp only [St.setv_e]; rw [hfr.2.2.1]; rfl

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vfRC.seqs_append (l1 l2 : List HS) :
    ∀ {A : St W} {tr1 tr2 : List IntegerQuery} {P1 P : ℕ → St W → Prop},
    vfRC O (seqs l1) A tr1 P1 →
    (∀ t1 A1, P1 t1 A1 → vfRC O (seqs l2) A1 tr2 (fun t2 A2 => P (t1 + t2) A2)) →
    vfRC O (seqs (l1 ++ l2)) A (tr1 ++ tr2) P := by
  induction l1 with
  | nil =>
    intro A tr1 tr2 P1 P h1 h2
    obtain ⟨t, A', E, p⟩ := h1
    change HExec O .skip A t tr1 A' at E
    cases E
    simpa using h2 0 A p
  | cons s r ih =>
    intro A tr1 tr2 P1 P h1 h2
    obtain ⟨t, A', E, p⟩ := h1
    change HExec O (.seq s (seqs r)) A t tr1 A' at E
    cases E with
    | seq _ _ _ A1 _ ta tb tra trb Ea Eb =>
      have h3 := ih (A := A1) (tr1 := trb) (tr2 := tr2) (P1 := fun t A => P1 (ta + t) A)
        (P := fun t A => P (ta + t) A) ⟨tb, A', Eb, p⟩
        (fun t1 A1' hp => (h2 _ _ hp).mono (fun t2 A2 hh => by rwa [Nat.add_assoc] at hh))
      obtain ⟨t', A'', E', p'⟩ := h3
      refine ⟨ta + t', A'', ?_, p'⟩
      rw [List.append_assoc]
      exact HExec.seq _ _ _ _ _ _ _ _ _ Ea E'

theorem vfRC.seqL {s1 s2 : HS} {A : St W} {tr : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A [] P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 tr (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A tr P := by
  have := vfRC.seq h1 h2; rwa [List.nil_append] at this

theorem vfRC.seqR {s1 s2 : HS} {A : St W} {tr : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A tr P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 [] (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A tr P := by
  have := vfRC.seq h1 h2; rwa [List.append_nil] at this

theorem vfKeep.sub {A1 A : St W} {S S' : List (Fin NV)} (h : vfKeep A1 A S)
    (hS : ∀ x ∈ S, x ∈ S') : vfKeep A1 A S' := h.mono hS

theorem vfKeep.get {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (x : Fin NV)
    (hx : 23 ≤ x.val ∧ x.val ≠ 28 ∧ x.val ≠ 29 ∧ x ∉ S) : A.v x = A1.v x :=
  h.1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

theorem vf_G_mono {N N' : ℕ} (h : N ≤ N') :
    cGet * (Nat.size N + 1) ^ 2 ≤ cGet * (Nat.size N' + 1) ^ 2 := by
  have := Nat.size_le_size h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem vf_qword (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1) (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b : ℤ} {qb k : ℕ} {e0 : ℕ → BitVec W}
    (hb : (A.v vBASE).toInt = b) (hep : (A.v vEP).toInt = (qb : ℤ) + k)
    (hoff : (A.v vOFF).toInt = k) (hone : A.v vONE = 1)
    (hk : (k : ℤ) + 1 < 2 ^ (W - 2)) (hqk : (qb : ℤ) + k + 1 < 2 ^ (W - 1))
    (he : ∀ j, A.e j = if qb ≤ j ∧ j < qb + k then VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ))
      else e0 j) :
    vfRC O qword A [] (fun t A' => t ≤ G + 50 ∧ vfDS A' M0 M1 N0 N1 ∧
      (A'.v vEP).toInt = (qb : ℤ) + (k + 1 : ℕ) ∧ (A'.v vOFF).toInt = ((k + 1 : ℕ) : ℤ) ∧
      (∀ j, A'.e j = if qb ≤ j ∧ j < qb + (k + 1) then
        VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ)) else e0 j) ∧
      vfKeep A A' [vX, vADR, vF, vEP, vOFF]) := by
  have h1W : (1 : ℤ) ≤ 2 ^ (W - 2) := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  unfold qword
  simp only [seqs]
  refine vfRC.seq0 (vf_vreadX (base := vBASE) (off := vOFF) (dst := vX) hW (by decide)
    (by decide) (by decide) (by decide) (by decide) hds hw0 hw1 hG0 hG1 hb hoff
    (by omega) (by omega)) ?_
  rintro t1 A2 ⟨ht1, hds2, hx, hk2, he2⟩
  have hEP2 : A2.v vEP = A.v vEP := hk2.get vEP (by decide)
  have hOFF2 : A2.v vOFF = A.v vOFF := hk2.get vOFF (by decide)
  have hONE2 : A2.v vONE = A.v vONE := hk2.get vONE (by decide)
  have hnat : A2.nat vEP = qb + k := by unfold St.nat; rw [hEP2, hep]; omega
  refine vfRC.step (HExec.eset vEP vX A2 (by rw [hEP2, hep]; omega)) ?_
  refine vfRC.step (HExec.add vEP vEP vONE _) ?_
  refine vfRC.step (HExec.add vOFF vOFF vONE _) (vfRC.skip ?_)
  have hEO : vOFF ≠ vEP := by decide
  have hOE : vONE ≠ vEP := by decide
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  refine ⟨by omega, ((hds2.sete _ _).setv vEP _ (by decide) (by decide)).setv vOFF _ (by decide)
    (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [St.setv_v, St.sete_v, if_neg hEO.symm, ↓reduceIte, hEP2, hONE2, hone]
    rw [vf_toInt_add (by omega) (by rw [hone1, hep]; omega) (by rw [hone1, hep]; omega), hone1,
      hep]
    push_cast; ring
  · simp only [St.setv_v, St.sete_v, if_neg hEO, if_neg hOE, ↓reduceIte, hOFF2, hONE2, hone]
    rw [vf_toInt_add (by omega) (by rw [hone1, hoff]; omega) (by rw [hone1, hoff]; omega), hone1,
      hoff]
    push_cast; ring
  · intro j
    simp only [St.setv_e, St.sete_e, hnat, he2, he j, hx]
    by_cases hj : j = qb + k
    · subst hj
      rw [if_pos rfl, if_pos (by omega)]
      congr 2; push_cast; omega
    · rw [if_neg hj]
      by_cases hj2 : qb ≤ j ∧ j < qb + k
      · rw [if_pos hj2, if_pos (by omega)]
      · rw [if_neg hj2, if_neg (by omega)]
  · exact (((hk2.sub (by decide)).sete _ _).setv vEP _ (Or.inl (by decide))).setv vOFF _
      (Or.inl (by decide))

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_phase1 (req resp : ℤ) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1) (hw0 : Win W (4 * N0 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) :
    vfRC O (seqs [.setc vA req, vget vA vBASE, .setc vA resp, vget vA vRB, .mov vEP vQB,
      .setc vOFF 0]) A []
      (fun t A' => t ≤ cC req + cC resp + 2 * G + 30 ∧ vfDS A' M0 M1 N0 N1 ∧
        A'.v vBASE = M0 (BitVec.ofInt W req) ∧ A'.v vRB = M0 (BitVec.ofInt W resp) ∧
        A'.v vEP = A.v vQB ∧ A'.v vOFF = BitVec.ofInt W 0 ∧
        vfKeep A A' [vA, vBASE, vRB, vEP, vOFF] ∧ A'.e = A.e) := by
  simp only [seqs]
  refine vfRC.step (HExec.setc vA req A) ?_
  refine vfRC.seq0 (vf_vget (key := vA) (dst := vBASE) (by decide) (by decide) (by decide)
    (hds.setv vA _ (by decide) (by decide)) hw0 hG0) ?_
  rintro t1 A1 ⟨ht1, hds1, hv1, hk1, he1⟩
  refine vfRC.step (HExec.setc vA resp A1) ?_
  refine vfRC.seq0 (vf_vget (key := vA) (dst := vRB) (by decide) (by decide) (by decide)
    (hds1.setv vA _ (by decide) (by decide)) hw0 hG0) ?_
  rintro t2 A2 ⟨ht2, hds2, hv2, hk2, he2⟩
  refine vfRC.step (HExec.mov vEP vQB A2) ?_
  refine vfRC.step (HExec.setc vOFF 0 _) (vfRC.skip ?_)
  have hc0 := cC_0
  have k1 : vfKeep A (A.setv vA (BitVec.ofInt W req)) [vA, vBASE, vRB, vEP, vOFF] :=
    (vfKeep.refl A _).setv _ _ (Or.inl (by decide))
  have k2 : vfKeep A A1 [vA, vBASE, vRB, vEP, vOFF] := k1.trans (hk1.sub (by decide))
  have k3 : vfKeep A (A1.setv vA (BitVec.ofInt W resp)) [vA, vBASE, vRB, vEP, vOFF] :=
    k2.setv _ _ (Or.inl (by decide))
  have k4 : vfKeep A A2 [vA, vBASE, vRB, vEP, vOFF] := k3.trans (hk2.sub (by decide))
  have hQB2 : A2.v vQB = A.v vQB := k4.get vQB (by decide)
  have hB2 : A2.v vBASE = A1.v vBASE := by
    rw [hk2.get vBASE (by decide)]; simp (config := { decide := true })
  refine ⟨by omega, (hds2.setv vEP _ (by decide) (by decide)).setv vOFF _ (by decide)
    (by decide), ?_, ?_, ?_, ?_, (k4.setv _ _ (Or.inl (by decide))).setv _ _ (Or.inl (by decide)),
    ?_⟩
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hB2, hv1]; simp
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hv2]; simp
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    exact hQB2
  · simp
  · simp only [St.setv_e]; rw [he2]; simp only [St.setv_e]; rw [he1]; rfl

def vfQI (A0 : St W) (S : List (Fin NV)) (A : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ)
    (b : ℤ) (qb k : ℕ) (e0 : ℕ → BitVec W) : Prop :=
  vfDS A M0 M1 N0 N1 ∧ (A.v vEP).toInt = (qb : ℤ) + k ∧ (A.v vOFF).toInt = k ∧
  (∀ j, A.e j = if qb ≤ j ∧ j < qb + k then VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ)) else e0 j) ∧
  vfKeep A0 A S

theorem vf_qword' (hW : 3 ≤ W) {A0 A : St W} {S : List (Fin NV)} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 G : ℕ} {b : ℤ} {qb k : ℕ} {e0 : ℕ → BitVec W}
    (hS : ∀ x ∈ [vX, vADR, vF, vEP, vOFF], x ∈ S) (hSb : vBASE ∉ S) (hSo : vONE ∉ S)
    (hb0 : (A0.v vBASE).toInt = b) (hone0 : A0.v vONE = 1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    (hk : (k : ℤ) + 1 < 2 ^ (W - 2)) (hqk : (qb : ℤ) + k + 1 < 2 ^ (W - 1))
    (h : vfQI A0 S A M0 M1 N0 N1 b qb k e0) :
    vfRC O qword A [] (fun t A' => t ≤ G + 50 ∧ vfQI A0 S A' M0 M1 N0 N1 b qb (k + 1) e0 ∧
      vfKeep A A' [vX, vADR, vF, vEP, vOFF]) := by
  obtain ⟨hds, hep, hoff, he, hkp⟩ := h
  refine (vf_qword hW hds hw0 hw1 hG0 hG1
    (by rw [hkp.get vBASE ⟨by decide, by decide, by decide, hSb⟩]; exact hb0) hep hoff
    (by rw [hkp.get vONE ⟨by decide, by decide, by decide, hSo⟩]; exact hone0) hk hqk he).mono ?_
  rintro t A' ⟨ht, hds', hep', hoff', he', hk'⟩
  exact ⟨ht, ⟨hds', hep', hoff', he', hkp.trans (hk'.sub hS)⟩, hk'⟩

theorem vf_toInt_small {x : BitVec W} {c : ℕ} (hW : 3 ≤ W) (h : x.toNat = c)
    (hc : (c : ℤ) < 2 ^ (W - 3)) : x.toInt = c := by
  have h3 : (2 : ℤ) ^ W = 8 * 2 ^ (W - 3) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  rw [BitVec.toInt_eq_toNat_of_lt, h]
  have : ((2 * x.toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by push_cast; rw [h]; omega
  exact_mod_cast this

theorem vf_phase2 (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b : ℤ} {qb count n : ℕ}
    (hb : (A.v vBASE).toInt = b) (hqb : (A.v vQB).toInt = qb) (hep : A.v vEP = A.v vQB)
    (hoff : A.v vOFF = BitVec.ofInt W 0) (hone : A.v vONE = 1)
    (hcnt : (VMem W M0 M1 (b + 1)).toNat = count) (hn : (VMem W M0 M1 b).toNat = n)
    (hsz : (qb : ℤ) + 4 * count + n + 8 < 2 ^ (W - 3)) :
    vfRC O (seqs [qword, qword, qword, qword, .add vT vQB vONE, .eget vCNT vT, .eget vNN vQB,
      .setc vC 0, .sub vC vC vCNT,
      .loop vC (seqs [qword, qword, qword, .add vC vC vONE])]) A []
      (fun t A' => t ≤ (4 + 3 * count) * (G + 50) + 6 * count + 60 ∧
        vfQI A [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] A' M0 M1 N0 N1 b qb
          (4 + 3 * count) A.e ∧
        (A'.v vCNT).toInt = count ∧ (A'.v vNN).toInt = n) := by
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have h4 : (2 : ℤ) ^ (W - 2) = 2 * 2 ^ (W - 3) := by rw [← pow_succ']; congr 1; omega
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  have hc0 := cC_0
  have hQ0 : vfQI A [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] A M0 M1 N0 N1 b qb 0 A.e :=
    ⟨hds, by rw [hep, hqb]; simp, by rw [hoff]; simp, fun j => by rw [if_neg (by omega)],
      vfKeep.refl A _⟩
  simp only [seqs]
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ0) ?_
  rintro t1 A1 ⟨ht1, hQ1, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ1) ?_
  rintro t2 A2 ⟨ht2, hQ2, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ2) ?_
  rintro t3 A3 ⟨ht3, hQ3, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ3) ?_
  rintro t4 A4 ⟨ht4, hQ4, -⟩
  obtain ⟨hds4, hep4, hoff4, he4, hk4⟩ := hQ4
  have hQB4 : A4.v vQB = A.v vQB := hk4.get vQB (by decide)
  have hONE4 : A4.v vONE = 1 := by rw [hk4.get vONE (by decide)]; exact hone
  have hBASE4 : A4.v vBASE = A.v vBASE := hk4.get vBASE (by decide)
  refine vfRC.step (HExec.add vT vQB vONE A4) ?_
  have hT5 : ((A4.setv vT (A4.v vQB + A4.v vONE)).v vT).toInt = (qb : ℤ) + 1 := by
    simp only [St.setv_v, ↓reduceIte, hQB4, hONE4]
    rw [vf_toInt_add (by omega) (by rw [hqb, hone1]; omega) (by rw [hqb, hone1]; omega), hqb,
      hone1]
  refine vfRC.step (HExec.eget vCNT vT _ (by rw [hT5]; omega)) ?_
  refine vfRC.step (HExec.eget vNN vQB _ (by
    simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [hQB4, hqb]; omega)) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC vCNT _) ?_
  set A5 := A4.setv vT (A4.v vQB + A4.v vONE) with hA5
  set A6 := A5.setv vCNT (A5.e (A5.nat vT)) with hA6
  set A7 := A6.setv vNN (A6.e (A6.nat vQB)) with hA7
  set A8 := A7.setv vC (BitVec.ofInt W 0) with hA8
  set A9 := A8.setv vC (A8.v vC - A8.v vCNT) with hA9
  have hcI : (VMem W M0 M1 (b + 1)).toInt = count := vf_toInt_small hW hcnt (by omega)
  have hnI : (VMem W M0 M1 b).toInt = n := vf_toInt_small hW hn (by omega)
  have hCNT6 : A6.v vCNT = VMem W M0 M1 (b + 1) := by
    have hn5 : A5.nat vT = qb + 1 := by unfold St.nat; rw [hT5]; omega
    simp only [hA6, St.setv_v, ↓reduceIte, hn5]
    rw [hA5, St.setv_e, he4, if_pos (by omega)]
    congr 2; push_cast; omega
  have hNN7 : A7.v vNN = VMem W M0 M1 b := by
    have hn6 : A6.nat vQB = qb := by
      unfold St.nat
      simp (config := { decide := true }) only [hA6, hA5, St.setv_v, ↓reduceIte]
      rw [hQB4, hqb]; omega
    simp only [hA7, St.setv_v, ↓reduceIte, hn6]
    rw [hA6, St.setv_e, hA5, St.setv_e, he4, if_pos (by omega)]
    simp
  have hCNT9 : A9.v vCNT = VMem W M0 M1 (b + 1) := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, St.setv_v, ↓reduceIte]; exact hCNT6
  have hNN9 : A9.v vNN = VMem W M0 M1 b := by
    simp (config := { decide := true }) only [hA9, hA8, St.setv_v, ↓reduceIte]; exact hNN7
  have hC9 : (A9.v vC).toInt = 0 - (count : ℤ) := by
    simp (config := { decide := true }) only [hA9, hA8, St.setv_v, ↓reduceIte]
    rw [show A7.v vCNT = VMem W M0 M1 (b + 1) by
      simp (config := { decide := true }) only [hA7, St.setv_v, ↓reduceIte]; exact hCNT6]
    rw [vf_toInt_sub (by omega) (by simp [hcI]; omega) (by simp [hcI]; omega), hcI]; simp
  have hds9 : vfDS A9 M0 M1 N0 N1 :=
    ((((hds4.setv vT _ (by decide) (by decide)).setv vCNT _ (by decide) (by decide)).setv vNN _
      (by decide) (by decide)).setv vC _ (by decide) (by decide)).setv vC _ (by decide) (by decide)
  have hk9 : vfKeep A A9 [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] :=
    ((((hk4.setv vT _ (Or.inl (by decide))).setv vCNT _ (Or.inl (by decide))).setv vNN _
      (Or.inl (by decide))).setv vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  have hEP9 : A9.v vEP = A4.v vEP := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, hA6, hA5, St.setv_v, ↓reduceIte]
  have hOFF9 : A9.v vOFF = A4.v vOFF := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, hA6, hA5, St.setv_v, ↓reduceIte]
  have hE9 : A9.e = A4.e := rfl
  have hBASE9 : (A9.v vBASE).toInt = b := by
    rw [hk9.get vBASE (by decide)]; exact hb
  have hONE9 : A9.v vONE = 1 := by rw [hk9.get vONE (by decide)]; exact hone

  refine vfRC.seq0 (vf_loop (O := O) vC (seqs [qword, qword, qword, .add vC vC vONE]) count
    (fun i t B => vfQI A9 [vX, vADR, vF, vEP, vOFF, vC] B M0 M1 N0 N1 b qb (4 + 3 * i) A.e ∧
      (B.v vC).toInt = (i : ℤ) - count ∧ t ≤ i * (3 * (G + 50) + 6))
    (fun k t B _ h => h.2.1) ?_ 0 A9 ⟨⟨hds9, by rw [hEP9, hep4], by rw [hOFF9, hoff4],
      fun j => by rw [hE9, he4 j], vfKeep.refl A9 _⟩, by rw [hC9]; simp, by simp⟩) ?_
  · intro i hi t B ⟨hQ, hC, ht⟩
    simp only [seqs]
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ) ?_
    rintro s1 B1 ⟨hs1, hQ1, hl1⟩
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ1) ?_
    rintro s2 B2 ⟨hs2, hQ2, hl2⟩
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ2) ?_
    rintro s3 B3 ⟨hs3, hQ3, hl3⟩
    refine vfRC.step (HExec.add vC vC vONE B3) (vfRC.skip ?_)
    have hC3 : B3.v vC = B.v vC := by
      rw [hl3.get vC (by decide), hl2.get vC (by decide), hl1.get vC (by decide)]
    have hONE3 : B3.v vONE = 1 := by
      rw [hQ3.2.2.2.2.get vONE (by decide)]; exact hONE9
    obtain ⟨d3, e3, o3, x3, k3⟩ := hQ3
    have harith : 4 + 3 * (i + 1) = 4 + 3 * i + 1 + 1 + 1 := by ring
    refine ⟨⟨d3.setv vC _ (by decide) (by decide), ?_, ?_, ?_, k3.setv vC _ (Or.inl (by decide))⟩,
      ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [e3, harith]
    · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [o3, harith]
    · intro j; rw [St.setv_e, x3 j, harith]
    · simp only [St.setv_v, ↓reduceIte]
      rw [hC3, hONE3, vf_toInt_add (by omega) (by rw [hC, hone1]; omega)
        (by rw [hC, hone1]; omega), hC, hone1]; push_cast; ring
    · rw [Nat.add_mul, one_mul]; omega
  · rintro s Bf ⟨r, ⟨⟨df, ef, of, xf, kf⟩, hCf, hr⟩, hsr⟩
    refine vfRC.skip ⟨?_, ⟨df, ef, of, xf, hk9.trans (kf.sub (by decide))⟩, ?_, ?_⟩
    · have : r ≤ count * (3 * (G + 50) + 6) := hr
      have e1 : (4 + 3 * count) * (G + 50) = 4 * (G + 50) + count * (3 * (G + 50)) := by ring
      have e2 : count * (3 * (G + 50) + 6) = count * (3 * (G + 50)) + 6 * count := by ring
      omega
    · rw [kf.get vCNT (by decide), hCNT9, hcI]
    · rw [kf.get vNN (by decide), hNN9, hnI]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b := by
  unfold isum
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem vf_win_mono {k k' : ℕ} (h : k ≤ k') (hw : Win W k') : Win W k := by
  unfold Win at *; omega

theorem vf_phase3 {A : St W} {qb ab : ℕ} {Q : IntegerQuery}
    (hqb : (A.v vQB).toInt = qb) (hep : (A.v vEP).toInt = ab) (hQ : readE A.e qb = Q)
    (hv : Q.Valid) :
    vfRC O (seqs [.mov vAB vEP, .flow vQB vAB]) A [Q]
      (fun t A' => t = 2 + (4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n) ∧
        A'.v = (A.setv vAB (A.v vEP)).v ∧ A'.a = A.a ∧
        A'.e = writeE A.e ab Q (O Q)) := by
  simp only [seqs]
  refine vfRC.seqL (vfRC.prim (HExec.mov vAB vEP A) (P := fun t A' => t = 2 ∧
    A' = A.setv vAB (A.v vEP)) ⟨rfl, rfl⟩) ?_
  rintro t1 A1 ⟨rfl, rfl⟩
  have hq : ((A.setv vAB (A.v vEP)).v vQB).toInt = qb := by
    simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; exact hqb
  have hr : ((A.setv vAB (A.v vEP)).v vAB).toInt = ab := by simp [hep]
  have hnq : (A.setv vAB (A.v vEP)).nat vQB = qb := by unfold St.nat; rw [hq]; simp
  have hnr : (A.setv vAB (A.v vEP)).nat vAB = ab := by unfold St.nat; rw [hr]; simp
  have hQ' : readE (A.setv vAB (A.v vEP)).e ((A.setv vAB (A.v vEP)).nat vQB) = Q := by
    rw [hnq]; exact hQ
  have E := HExec.flow (O := O) vQB vAB (A.setv vAB (A.v vEP)) (by rw [hq]; omega)
    (by rw [hr]; omega) (by rw [hQ']; exact hv)
  rw [hQ', hnr] at E
  refine vfRC.seqR (vfRC.prim E (P := fun t A' => t = 4 + 4 * Q.graph.arcs.length +
    2 * Q.graph.n ∧ A' = ⟨(A.setv vAB (A.v vEP)).v, A.a, writeE A.e ab Q (O Q)⟩) ⟨rfl, rfl⟩) ?_
  rintro t2 A2 ⟨rfl, rfl⟩
  exact vfRC.skip ⟨by omega, rfl, rfl, rfl⟩

def vfWI (Am : St W) (B : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ) (rb : ℤ) (ab Lw : ℕ)
    (e2 : ℕ → BitVec W) (k t G : ℕ) : Prop :=
  ∃ N0' N1' : ℕ, ∃ M0' M1' : BitVec W → BitVec W,
    N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ N0 + N1 + k ∧ vfDS B M0' M1' N0' N1' ∧
    (∀ a, VMem W M0' M1' a = if rb ≤ a ∧ a < rb + k then e2 (ab + (a - rb).toNat)
      else VMem W M0 M1 a) ∧
    (B.v vEP).toInt = (ab : ℤ) + k ∧ (B.v vOFF).toInt = k ∧ (B.v vC).toInt = (k : ℤ) - Lw ∧
    B.e = e2 ∧ vfKeep Am B [vX, vADR, vF, vEP, vOFF, vC] ∧
    t ≤ k * (G + 115) + cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))

theorem vf_copy_step (hW : 3 ≤ W) {Am B : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 Nt G : ℕ}
    {rb : ℤ} {ab Lw : ℕ} {e2 : ℕ → BitVec W} {k t : ℕ}
    (hrb : (Am.v vRB).toInt = rb) (hone : Am.v vONE = 1)
    (hNt : N0 + N1 + Lw ≤ Nt) (hwin : Win W (8 * Nt + 8))
    (hG : cGet * (Nat.size Nt + 1) ^ 2 ≤ G)
    (hk : k < Lw) (hL1 : (Lw : ℤ) + 1 < 2 ^ (W - 2)) (hL2 : (ab : ℤ) + Lw + 1 < 2 ^ (W - 1))
    (h : vfWI Am B M0 M1 N0 N1 rb ab Lw e2 k t G) :
    vfRC O (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
      .add vC vC vONE]) B [] (fun t' B' => vfWI Am B' M0 M1 N0 N1 rb ab Lw e2 (k + 1)
        (t + t' + 5) G) := by
  obtain ⟨N0', N1', M0', M1', hn0, hn1, hn01, hds, hmap, hep, hoff, hc, he, hkp, ht⟩ := h
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  simp only [seqs]
  refine vfRC.step (HExec.eget vX vEP B (by rw [hep]; omega)) ?_
  have hnat : B.nat vEP = ab + k := by unfold St.nat; rw [hep]; omega
  set B1 := B.setv vX (B.e (B.nat vEP)) with hB1
  have hds1 : vfDS B1 M0' M1' N0' N1' := hds.setv _ _ (by decide) (by decide)
  have hRB1 : (B1.v vRB).toInt = rb := by
    rw [hB1, St.setv_v, if_neg (by decide), hkp.get vRB (by decide), hrb]
  have hOFF1 : (B1.v vOFF).toInt = k := by rw [hB1, St.setv_v, if_neg (by decide), hoff]
  have hX1 : B1.v vX = e2 (ab + k) := by rw [hB1, St.setv_v, if_pos rfl, hnat, he]
  have hw0 : Win W (4 * N0' + 8) := vf_win_mono (by omega) hwin
  have hw1 : Win W (4 * N1' + 8) := vf_win_mono (by omega) hwin
  have hG0 : cGet * (Nat.size N0' + 1) ^ 2 ≤ G := (vf_G_mono (by omega)).trans hG
  have hG1 : cGet * (Nat.size N1' + 1) ^ 2 ≤ G := (vf_G_mono (by omega)).trans hG
  refine vfRC.seq0 (vf_vwriteX (base := vRB) (off := vOFF) (val := vX) hW (by decide) (by decide)
    (by decide) (by decide) (by decide) hds1 hw0 hw1 hG0 hG1 hRB1 hOFF1 (by omega)
    (by omega)) ?_
  rintro tw B2 ⟨N0'', N1'', M0'', M1'', h0, h1, h01, hds2, hmap2, hk2, he2, htw⟩
  have hEP2 : B2.v vEP = B.v vEP := by
    rw [hk2.get vEP (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hOFF2 : B2.v vOFF = B.v vOFF := by
    rw [hk2.get vOFF (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hC2 : B2.v vC = B.v vC := by
    rw [hk2.get vC (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hONE2 : B2.v vONE = 1 := by
    rw [hk2.get vONE (by decide), hB1, St.setv_v, if_neg (by decide),
      hkp.get vONE (by decide), hone]
  refine vfRC.step (HExec.add vEP vEP vONE B2) ?_
  refine vfRC.step (HExec.add vOFF vOFF vONE _) ?_
  refine vfRC.step (HExec.add vC vC vONE _) (vfRC.skip ?_)
  have i1 := vf_isum_mono hn0
  have i2 := vf_isum_mono hn1
  have i3 := vf_isum_mono h0
  have i4 := vf_isum_mono h1
  refine ⟨N0'', N1'', M0'', M1'', hn0.trans h0, hn1.trans h1, by omega,
    ((hds2.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)).setv _ _
      (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hmap2, Function.update_apply]
    by_cases ha : a = rb + k
    · rw [if_pos ha, if_pos (by omega), hX1]; congr 2; subst ha; simp
    · rw [if_neg ha, hmap a]
      by_cases ha2 : rb ≤ a ∧ a < rb + k
      · rw [if_pos ha2, if_pos (by omega)]
      · rw [if_neg ha2, if_neg (by omega)]
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hEP2, hONE2, vf_toInt_add (by omega) (by rw [hep, hone1]; omega)
      (by rw [hep, hone1]; omega), hep, hone1]; push_cast; ring
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hOFF2, hONE2, vf_toInt_add (by omega) (by rw [hoff, hone1]; omega)
      (by rw [hoff, hone1]; omega), hoff, hone1]; push_cast; ring
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hC2, hONE2, vf_toInt_add (by omega) (by rw [hc, hone1]; omega)
      (by rw [hc, hone1]; omega), hc, hone1]; push_cast; ring
  · simp only [St.setv_e]; rw [he2, hB1, St.setv_e, he]
  · exact ((((hkp.setv vX _ (Or.inl (by decide))).trans (hk2.sub (by decide))).setv vEP _
      (Or.inl (by decide))).setv vOFF _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  · simp only [cIns] at ht htw ⊢
    rw [Nat.add_mul, one_mul]
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_phase4 (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 Nt G : ℕ}
    {rb : ℤ} {ab count n : ℕ} {e2 : ℕ → BitVec W}
    (hds : vfDS A M0 M1 N0 N1) (hab : (A.v vAB).toInt = ab) (hcnt : (A.v vCNT).toInt = count)
    (hnn : (A.v vNN).toInt = n) (hrb : (A.v vRB).toInt = rb) (hone : A.v vONE = 1)
    (he : A.e = e2) (hNt : N0 + N1 + (count + n) ≤ Nt) (hwin : Win W (8 * Nt + 8))
    (hG : cGet * (Nat.size Nt + 1) ^ 2 ≤ G)
    (hL1 : ((count + n : ℕ) : ℤ) + 1 < 2 ^ (W - 2))
    (hL2 : (ab : ℤ) + (count + n : ℕ) + 1 < 2 ^ (W - 1)) :
    vfRC O (seqs [.setc vOFF 0, .mov vEP vAB, .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
      .loop vC (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
        .add vC vC vONE])]) A []
      (fun t A' => ∃ s, vfWI A A' M0 M1 N0 N1 rb ab (count + n) e2 (count + n) s G ∧
        t ≤ s + 20) := by
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hc0 := cC_0
  simp only [seqs]
  refine vfRC.step (HExec.setc vOFF 0 A) ?_
  refine vfRC.step (HExec.mov vEP vAB _) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC vCNT _) ?_
  refine vfRC.step (HExec.sub vC vC vNN _) ?_
  set A1 := (A.setv vOFF (BitVec.ofInt W 0)).setv vEP ((A.setv vOFF (BitVec.ofInt W 0)).v vAB)
    with hA1
  set A2 := A1.setv vC (BitVec.ofInt W 0) with hA2
  set A3 := A2.setv vC (A2.v vC - A2.v vCNT) with hA3
  set A4 := A3.setv vC (A3.v vC - A3.v vNN) with hA4
  have hcnt2 : A2.v vCNT = A.v vCNT := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]
  have hnn3 : A3.v vNN = A.v vNN := by
    simp (config := { decide := true }) only [hA3, hA2, hA1, St.setv_v, ↓reduceIte]
  have hC3 : (A3.v vC).toInt = -(count : ℤ) := by
    simp only [hA3, St.setv_v, ↓reduceIte]
    rw [hcnt2, hA2, St.setv_v, if_pos rfl, vf_toInt_sub (by omega) (by simp [hcnt]; omega)
      (by simp [hcnt]; omega), hcnt]; simp
  have hC4 : (A4.v vC).toInt = (0 : ℤ) - (count + n : ℕ) := by
    simp only [hA4, St.setv_v, ↓reduceIte]
    rw [hnn3, vf_toInt_sub (by omega) (by rw [hC3, hnn]; omega) (by rw [hC3, hnn]; omega), hC3,
      hnn]; push_cast; ring
  have hEP4 : (A4.v vEP).toInt = (ab : ℤ) + (0 : ℕ) := by
    simp (config := { decide := true }) only [hA4, hA3, hA2, hA1, St.setv_v, ↓reduceIte]
    rw [hab]; simp
  have hOFF4 : (A4.v vOFF).toInt = ((0 : ℕ) : ℤ) := by
    simp (config := { decide := true }) only [hA4, hA3, hA2, hA1, St.setv_v, ↓reduceIte]
    simp
  have hds4 : vfDS A4 M0 M1 N0 N1 :=
    ((((hds.setv vOFF _ (by decide) (by decide)).setv vEP _ (by decide) (by decide)).setv vC _
      (by decide) (by decide)).setv vC _ (by decide) (by decide)).setv vC _ (by decide) (by decide)
  have hk4 : vfKeep A A4 [vX, vADR, vF, vEP, vOFF, vC] :=
    (((((vfKeep.refl A _).setv vOFF _ (Or.inl (by decide))).setv vEP _ (Or.inl (by decide))).setv
      vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  have hI0 : vfWI A A4 M0 M1 N0 N1 rb ab (count + n) e2 0 0 G :=
    ⟨N0, N1, M0, M1, le_rfl, le_rfl, by omega, hds4, fun a => by rw [if_neg (by omega)], hEP4,
      hOFF4, hC4, he, hk4, by simp⟩
  refine vfRC.seq0 (vf_loop (O := O) vC _ (count + n)
    (fun k t B => vfWI A B M0 M1 N0 N1 rb ab (count + n) e2 k t G)
    (fun k t B _ h => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := h; exact hc)
    (fun k hk t B h => vf_copy_step hW hrb hone hNt hwin hG hk hL1 hL2 h) 0 A4 hI0) ?_
  rintro t' A' ⟨s, hs, hts⟩
  exact vfRC.skip ⟨s, hs, by omega⟩

theorem vf_phase5 (hW : 3 ≤ W) {A : St W} {qb L pc : ℕ} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 : ℕ} (hds : vfDS A M0 M1 N0 N1) (hqb : (A.v vQB).toInt = qb)
    (hep : (A.v vEP).toInt = (qb : ℤ) + L) (hone : A.v vONE = 1)
    (hpc : A.v vPC = BitVec.ofNat W pc) (hL : (qb : ℤ) + L + 1 < 2 ^ (W - 1)) :
    vfRC O (seqs [.setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
      .loop vC (seqs [.eset vT vZ, .add vT vT vONE, .add vC vC vONE]), .add vPC vPC vONE]) A []
      (fun t A' => t ≤ 8 * L + 20 ∧ vfDS A' M0 M1 N0 N1 ∧
        (∀ j, A'.e j = if qb ≤ j ∧ j < qb + L then 0 else A.e j) ∧
        A'.v vPC = BitVec.ofNat W (pc + 1) ∧ vfKeep A A' [vZ, vT, vC, vPC] ∧ A'.a = A.a) := by
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  have hc0 := cC_0
  simp only [seqs]
  refine vfRC.step (HExec.setc vZ 0 A) ?_
  refine vfRC.step (HExec.mov vT vQB _) ?_
  refine vfRC.step (HExec.sub vC vQB vEP _) ?_
  set A1 := ((A.setv vZ (BitVec.ofInt W 0)).setv vT ((A.setv vZ (BitVec.ofInt W 0)).v vQB))
    with hA1
  set A2 := A1.setv vC (A1.v vQB - A1.v vEP) with hA2
  have hQB1 : A1.v vQB = A.v vQB := by
    simp (config := { decide := true }) only [hA1, St.setv_v, ↓reduceIte]
  have hEP1 : A1.v vEP = A.v vEP := by
    simp (config := { decide := true }) only [hA1, St.setv_v, ↓reduceIte]
  have hT2 : (A2.v vT).toInt = (qb : ℤ) + (0 : ℕ) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]; rw [hqb]; simp
  have hC2 : (A2.v vC).toInt = ((0 : ℕ) : ℤ) - L := by
    simp only [hA2, St.setv_v, ↓reduceIte]
    rw [hQB1, hEP1, vf_toInt_sub (by omega) (by rw [hqb, hep]; omega) (by rw [hqb, hep]; omega),
      hqb, hep]; push_cast; ring
  have hZ2 : A2.v vZ = BitVec.ofInt W 0 := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]
  have hds2 : vfDS A2 M0 M1 N0 N1 :=
    (((hds.setv vZ _ (by decide) (by decide)).setv vT _ (by decide) (by decide)).setv vC _
      (by decide) (by decide))
  have hk2 : vfKeep A A2 [vZ, vT, vC] :=
    ((((vfKeep.refl A _).setv vZ _ (Or.inl (by decide))).setv vT _ (Or.inl (by decide))).setv
      vC _ (Or.inl (by decide)))
  refine vfRC.seq0 (vf_loop (O := O) vC _ L
    (fun k t B => vfDS B M0 M1 N0 N1 ∧ (B.v vT).toInt = (qb : ℤ) + k ∧
      (B.v vC).toInt = (k : ℤ) - L ∧ B.v vZ = BitVec.ofInt W 0 ∧
      (∀ j, B.e j = if qb ≤ j ∧ j < qb + k then 0 else A.e j) ∧ vfKeep A B [vZ, vT, vC] ∧
      B.a = A.a ∧ t ≤ k * 8)
    (fun k t B _ h => h.2.2.1) ?_ 0 A2 ⟨hds2, hT2, hC2, hZ2,
      fun j => by rw [if_neg (by omega)]; rfl, hk2, rfl, by simp⟩) ?_
  · intro k hk t B ⟨hdsB, hT, hC, hZ, he, hkB, haB, ht⟩
    have hONEB : B.v vONE = 1 := by rw [hkB.get vONE (by decide), hone]
    try simp only [seqs]
    refine vfRC.step (HExec.eset vT vZ B (by rw [hT]; omega)) ?_
    refine vfRC.step (HExec.add vT vT vONE _) ?_
    refine vfRC.step (HExec.add vC vC vONE _) (vfRC.skip ?_)
    have hnat : B.nat vT = qb + k := by unfold St.nat; rw [hT]; omega
    refine ⟨((hdsB.sete _ _).setv vT _ (by decide) (by decide)).setv vC _ (by decide)
      (by decide), ?_, ?_, ?_, ?_, ((hkB.sete _ _).setv vT _ (Or.inl (by decide))).setv vC _
      (Or.inl (by decide)), ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]
      rw [hONEB, vf_toInt_add (by omega) (by rw [hT, hone1]; omega) (by rw [hT, hone1]; omega),
        hT, hone1]; push_cast; ring
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]
      rw [hONEB, vf_toInt_add (by omega) (by rw [hC, hone1]; omega) (by rw [hC, hone1]; omega),
        hC, hone1]; push_cast; ring
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]; exact hZ
    · intro j
      simp only [St.setv_e, St.sete_e, hnat, hZ]
      by_cases hj : j = qb + k
      · rw [if_pos hj, if_pos (by omega)]; simp
      · rw [if_neg hj, he j]
        by_cases hj2 : qb ≤ j ∧ j < qb + k
        · rw [if_pos hj2, if_pos (by omega)]
        · rw [if_neg hj2, if_neg (by omega)]
    · simp only [St.setv_a, St.sete_a]; exact haB
    · rw [Nat.add_mul, one_mul]; omega
  · rintro t3 B ⟨s, ⟨hdsB, -, -, -, he, hkB, haB, ht⟩, hts⟩
    have hPCB : B.v vPC = BitVec.ofNat W pc := by rw [hkB.get vPC (by decide), hpc]
    have hONEB : B.v vONE = 1 := by rw [hkB.get vONE (by decide), hone]
    refine vfRC.step (HExec.add vPC vPC vONE B) (vfRC.skip ?_)
    refine ⟨by omega, hdsB.setv vPC _ (by decide) (by decide), ?_, ?_,
      (hkB.sub (by decide)).setv vPC _ (Or.inl (by decide)), ?_⟩
    · intro j; simp only [St.setv_e]; exact he j
    · simp only [St.setv_v, ↓reduceIte]; rw [hPCB, hONEB, BitVec.ofNat_add]; rfl
    · simp only [St.setv_a]; exact haB

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

theorem vf_readE_copy {e : ℕ → BitVec W} {m : ℤ → BitVec W} {req b : ℤ} {qb : ℕ}
    (hb : (m req).toInt = b)
    (he : ∀ j, qb ≤ j → j < qb + (4 + 3 * (m (b + 1)).toNat) →
      e j = m (b + ((j - qb : ℕ) : ℤ))) :
    readE e qb = readQuery m req := by
  have e0 : e qb = m b := by rw [he qb le_rfl (by omega)]; simp
  have ek : ∀ k : ℕ, k < 4 + 3 * (m (b + 1)).toNat → e (qb + k) = m (b + k) := by
    intro k hk; rw [he _ (by omega) (by omega)]; congr 2; omega
  have e1 : e (qb + 1) = m (b + 1) := by have := ek 1 (by omega); simpa using this
  have e2 : e (qb + 2) = m (b + 2) := by have := ek 2 (by omega); simpa using this
  have e3 : e (qb + 3) = m (b + 3) := by have := ek 3 (by omega); simpa using this
  have e4 : ∀ i, i < (m (b + 1)).toNat → e (qb + 4 + 3 * i) = m (b + 4 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (4 + 3 * i) (by omega)
    rw [show qb + 4 + 3 * i = qb + (4 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have e5 : ∀ i, i < (m (b + 1)).toNat → e (qb + 5 + 3 * i) = m (b + 5 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (5 + 3 * i) (by omega)
    rw [show qb + 5 + 3 * i = qb + (5 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have e6 : ∀ i, i < (m (b + 1)).toNat → e (qb + 6 + 3 * i) = m (b + 6 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (6 + 3 * i) (by omega)
    rw [show qb + 6 + 3 * i = qb + (6 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have hl : ∀ c : ℕ, (do let a ← List.range c; pure (a:ℤ) : List ℤ) =
      (List.range c).map (fun a : ℕ => (a:ℤ)) := by
    intro c; simp only [List.pure_def, List.bind_eq_flatMap]
    induction (List.range c) <;> simp_all
  unfold readE readQuery
  simp only [hb, e0, e1, e2, e3, hl, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [e4 i hi, e5 i hi, e6 i hi]

theorem vf_writeAnswer_eq (m : ℤ → BitVec W) (e : ℕ → BitVec W) (rb : ℤ) (ab : ℕ)
    (Q : IntegerQuery) (Ans : IntegerAnswer) (a : ℤ) :
    writeAnswer m rb Q Ans a =
      if rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) then
        writeE e ab Q Ans (ab + (a - rb).toNat) else m a := by
  unfold writeAnswer writeE
  have hab : ab + (a - rb).toNat - ab = (a - rb).toNat := by omega
  by_cases h1 : rb ≤ a ∧ a < rb + Q.graph.arcs.length
  · rw [if_pos h1, if_pos (show rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) by
      push_cast; omega), if_pos (show ab ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length by omega), hab]
  · rw [if_neg h1]
    by_cases h2 : rb + Q.graph.arcs.length ≤ a ∧ a < rb + Q.graph.arcs.length + Q.graph.n
    · rw [if_pos h2, if_pos (show rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) by
        push_cast; omega), if_neg (show ¬ (ab ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length) by omega),
        if_pos (show ab + Q.graph.arcs.length ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length + Q.graph.n by omega)]
      rw [show ab + (a - rb).toNat - ab - Q.graph.arcs.length =
        (a - rb - Q.graph.arcs.length).toNat by omega]
    · rw [if_neg h2, if_neg (show ¬ (rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ))
        by push_cast; omega)]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem vfKeep.big {W : ℕ} {A A' : St W} {S : List (Fin NV)} (h : vfKeep A A' S)
    (hS : ∀ y ∈ S, y.val < 56) (x : Fin NV) (hx : 56 ≤ x.val) : A'.v x = A.v x :=
  h.1 x (by omega) (by omega) (by omega) (fun hm => by have := hS x hm; omega)

theorem vf_time_bound (count n X Y : ℕ) (hXY : X ≤ Y) (hY : 1 ≤ Y) :
    2 * (1000 * X) + 30 + ((4 + 3 * count) * (1000 * X + 50) + 6 * count + 60) +
      (2 + (4 + 4 * count + 2 * n)) + ((count + n) * (1000 * X + 115) + 20) +
      (8 * (4 + 3 * count + (count + n)) + 20)
      ≤ 5000 * (4 + 4 * count + 2 * n) * Y := by
  have a1 : (4 + 4 * count + 2 * n) * X ≤ (4 + 4 * count + 2 * n) * Y :=
    Nat.mul_le_mul_left _ hXY
  have a2 : (4 + 4 * count + 2 * n) ≤ (4 + 4 * count + 2 * n) * Y := Nat.le_mul_of_pos_right _ hY
  nlinarith [a1, a2]

theorem vf_time_final (t1 t2 t3 t4 t5 s count n X Y creq cresp D : ℕ) (hXY : X ≤ Y) (hY : 1 ≤ Y)
    (ht1 : t1 ≤ creq + cresp + 2 * (cGet * X) + 30)
    (ht2 : t2 ≤ (4 + 3 * count) * (cGet * X + 50) + 6 * count + 60)
    (ht3 : t3 = 2 + (4 + 4 * count + 2 * n)) (ht4 : t4 ≤ s + 20)
    (hs : s ≤ (count + n) * (cGet * X + 115) + cIns * D)
    (ht5 : t5 ≤ 8 * (4 + 3 * count + (count + n)) + 20) :
    t1 + (t2 + (t3 + (t4 + t5))) ≤ creq + cresp + cFlow * (4 + 4 * count + 2 * n) * Y +
      cIns * D := by
  have hT := vf_time_bound count n X Y hXY hY
  have e1 : cFlow = 5000 := rfl
  have e2 : cGet = 1000 := rfl
  rw [e1]; rw [e2] at ht1 ht2 hs
  omega

theorem flowBlock_spec : FlowBlockSpec := by
  intro W O req resp hq1 hq2 hr1 hr2 A mP pc N0 N1 hrel hvalid hbound
  obtain ⟨M0, M1, hd0, hd1, hmP, hpc, hrun, hone, hqb0, hqbe⟩ := hrel
  generalize hQ : readQuery mP req = Q at hvalid hbound ⊢
  obtain ⟨b, hb⟩ : ∃ b, (mP req).toInt = b := ⟨_, rfl⟩
  obtain ⟨count, hcount⟩ : ∃ c, (mP (b + 1)).toNat = c := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ c, (mP b).toNat = c := ⟨_, rfl⟩
  have hlen : Q.graph.arcs.length = count := by rw [← hQ, ← hcount]; simp [readQuery, hb]
  have hQn : Q.graph.n = n := by rw [← hQ, ← hn]; simp [readQuery, hb]
  obtain ⟨qb, hqbN⟩ : ∃ q, (A.v vQB).toInt.toNat = q := ⟨_, rfl⟩
  have hqb : (A.v vQB).toInt = qb := by omega
  rw [hqbN] at hbound
  rw [hlen, hQn] at hbound ⊢
  obtain ⟨hwin, hsz⟩ := hbound
  have hW : 4 ≤ W := by
    by_contra h
    have h0 : W - 3 = 0 := by omega
    rw [h0] at hsz; simp at hsz
  have hW3 : 3 ≤ W := by omega
  have hszZ : (qb : ℤ) + 8 * ((N0 + N1 + (4 + 4 * count + 2 * n) : ℕ) : ℤ) + 8 < 2 ^ (W - 3) := by
    exact_mod_cast hsz
  have h12 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have h23 : (2 : ℤ) ^ (W - 2) = 2 * 2 ^ (W - 3) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨G, hGdef⟩ : ∃ G, G = cGet * (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 :=
    ⟨_, rfl⟩
  have hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G := hGdef ▸ vf_G_mono (by omega)
  have hw0 : Win W (4 * N0 + 4) := vf_win_mono (by omega) hwin
  have hw1 : Win W (4 * N1 + 4) := vf_win_mono (by omega) hwin
  have hds : vfDS A M0 M1 N0 N1 := ⟨hd0, hd1⟩
  have hreqM : M0 (BitVec.ofInt W req) = mP req := by
    rw [hmP, vf_vmem_R0 (by omega) hq1 hq2]
  have hrespM : M0 (BitVec.ofInt W resp) = mP resp := by
    rw [hmP, vf_vmem_R0 (by omega) hr1 hr2]
  have key : vfRC O (flowBlock req resp) A [Q] (fun t A' => ∃ N0' N1', N0 ≤ N0' ∧ N1 ≤ N1' ∧
      N0' + N1' ≤ N0 + N1 + (4 + 4 * count + 2 * n) ∧
      VRel A' (writeAnswer mP (mP resp).toInt Q (O Q)) (pc + 1) N0' N1' ∧ VFrame A A' ∧
      t ≤ cC req + cC resp + cFlow * (4 + 4 * count + 2 * n) *
        (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 +
        cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))) := by
    rw [show flowBlock req resp = seqs ([.setc vA req, vget vA vBASE, .setc vA resp, vget vA vRB,
      .mov vEP vQB, .setc vOFF 0] ++ ([qword, qword, qword, qword, .add vT vQB vONE,
      .eget vCNT vT, .eget vNN vQB, .setc vC 0, .sub vC vC vCNT,
      .loop vC (seqs [qword, qword, qword, .add vC vC vONE])] ++ ([.mov vAB vEP, .flow vQB vAB] ++
      ([.setc vOFF 0, .mov vEP vAB, .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
      .loop vC (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
        .add vC vC vONE])] ++
      [.setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
      .loop vC (seqs [.eset vT vZ, .add vT vT vONE, .add vC vC vONE]), .add vPC vPC vONE]))))
      from rfl]
    rw [show [Q] = ([] : List IntegerQuery) ++ ([] ++ ([Q] ++ ([] ++ []))) from rfl]

    refine vfRC.seqs_append _ _ (vf_phase1 (O := O) req resp hds hw0 hG0) ?_
    rintro t1 A1 ⟨ht1, hds1, hB1, hRB1, hEP1, hOFF1, hk1, he1⟩
    have hqb1 : (A1.v vQB).toInt = qb := by rw [hk1.get vQB (by decide), hqb]

    refine vfRC.seqs_append _ _ (vf_phase2 (O := O) hW3 hds1 hw0 hw1 hG0 hG1 (b := b)
      (qb := qb) (count := count) (n := n) (by rw [hB1, hreqM, hb]) hqb1
      (by rw [hEP1, hk1.get vQB (by decide)]) hOFF1 (by rw [hk1.get vONE (by decide), hone])
      (by rw [← hmP]; exact hcount) (by rw [← hmP]; exact hn) (by push_cast at hszZ; omega)) ?_
    rintro t2 A2 ⟨ht2, ⟨hds2, hEP2, hOFF2, he2, hk2⟩, hCNT2, hNN2⟩
    have hqb2 : (A2.v vQB).toInt = qb := by rw [hk2.get vQB (by decide), hqb1]
    have hQ2 : readE A2.e qb = Q := by
      rw [← hQ]
      refine vf_readE_copy hb (fun j h1 h2 => ?_)
      rw [he2 j, if_pos ⟨h1, by rw [hcount] at h2; exact h2⟩, hmP]

    refine vfRC.seqs_append _ _ (vf_phase3 (O := O) (ab := qb + (4 + 3 * count)) hqb2
      (by rw [hEP2]; push_cast; ring) hQ2 hvalid) ?_
    rintro t3 A3 ⟨ht3, hv3, ha3, he3⟩
    rw [hlen, hQn] at ht3
    have hds3 : vfDS A3 M0 M1 N0 N1 :=
      (hds2.setv vAB (A2.v vEP) (by decide) (by decide)).congr (by rw [hv3]) (by rw [hv3])
        (fun t _ => by rw [ha3]; rfl)
    have g3 : ∀ x : Fin NV, x ≠ vAB → A3.v x = A2.v x := fun x hx => by
      rw [hv3, St.setv_v, if_neg hx]
    have hone3 : A3.v vONE = 1 := by
      rw [g3 vONE (by decide), hk2.get vONE (by decide), hk1.get vONE (by decide), hone]

    refine vfRC.seqs_append _ _ (vf_phase4 (O := O) hW3 (Nt := N0 + N1 + (4 + 4 * count + 2 * n))
      (G := G) (rb := (mP resp).toInt) (ab := qb + (4 + 3 * count)) (count := count) (n := n)
      hds3 (by rw [hv3]; simp only [St.setv_v, ↓reduceIte]; rw [hEP2]; push_cast; ring)
      (by rw [g3 vCNT (by decide)]; exact hCNT2) (by rw [g3 vNN (by decide)]; exact hNN2)
      (by rw [g3 vRB (by decide), hk2.get vRB (by decide), hRB1, hrespM]) hone3 he3
      (by omega) hwin (by rw [hGdef]) (by push_cast at hszZ ⊢; omega)
      (by push_cast at hszZ ⊢; omega)) ?_
    rintro t4 A4 ⟨s, ⟨N0', N1', M0', M1', hn0, hn1, hn01, hds4, hmap4, hEP4, hOFF4, hC4, he4,
      hk4, hs⟩, ht4⟩
    have hpc4 : A4.v vPC = BitVec.ofNat W pc := by
      rw [hk4.get vPC (by decide), g3 vPC (by decide), hk2.get vPC (by decide),
        hk1.get vPC (by decide), hpc]

    refine (vf_phase5 (O := O) hW3 (qb := qb) (L := 4 + 3 * count + (count + n)) (pc := pc) hds4
      (by rw [hk4.get vQB (by decide), g3 vQB (by decide), hqb2])
      (by rw [hEP4]; push_cast; ring) (by rw [hk4.get vONE (by decide), hone3]) hpc4
      (by push_cast at hszZ ⊢; omega)).mono ?_
    rintro t5 A5 ⟨ht5, hds5, he5, hpc5, hk5, ha5⟩
    have k3 : vfKeep A2 A3 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] :=
      ⟨fun x _ _ _ h4 => g3 x (by rintro rfl; exact h4 (by decide)), fun t _ => by rw [ha3]⟩
    have kAll : vfKeep A A5 [vA, vBASE, vRB, vEP, vOFF, vX, vADR, vF, vT, vCNT, vNN, vC, vAB, vZ,
        vPC] :=
      ((((hk1.sub (by decide)).trans (hk2.sub (by decide))).trans k3).trans
        (hk4.sub (by decide))).trans (hk5.sub (by decide))
    have heA : A5.e = A.e := by
      funext j
      rw [he5 j]
      split_ifs with h
      · exact (hqbe j (by rw [hqbN]; exact h.1)).symm
      · rw [he4]
        simp only [writeE, hlen, hQn]
        rw [if_neg (by omega), if_neg (by omega), he2 j, if_neg (by omega), he1]
    refine ⟨N0', N1', hn0, hn1, by omega, ⟨M0', M1', hds5.1, hds5.2, fun a => ?_, hpc5,
      by rw [kAll.get vRUN (by decide), hrun], by rw [kAll.get vONE (by decide), hone],
      by rw [kAll.get vQB (by decide)]; exact hqb0,
      by rw [kAll.get vQB (by decide), heA]; exact hqbe⟩,
      ⟨fun x hx => kAll.big (by decide) x hx, fun t ht => kAll.2 t ht, heA,
        kAll.get vQB (by decide)⟩, ?_⟩
    · rw [vf_writeAnswer_eq mP A2.e (mP resp).toInt (qb + (4 + 3 * count)), hmap4 a, hlen, hQn,
        ← hmP]
    · have hXY : (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 1) ^ 2 ≤
          (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega) _
      have hY : 1 ≤ (Nat.size (N0 + N1 + (4 + 4 * count + 2 * n)) + 2) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      subst hGdef
      exact vf_time_final _ _ _ _ _ _ _ _ _ _ _ _ _ hXY hY ht1 ht2 ht3 ht4 hs ht5
  obtain ⟨t, A', E, N0', N1', h1, h2, h3, h4, h5, h6⟩ := key
  exact ⟨N0', N1', t, A', h1, h2, h3, E, h4, h5, h6⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_dinvL_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    {L : ℕ → List (BitVec W × BitVec W)} (h : DInvL I A M N L)
    (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) : DInvL I A' M N L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  refine ⟨by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i, fun i hi => by rw [epw]; exact h3 i hi,
    h4, h5, fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem vm_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, hL⟩ := h; exact ⟨L, vm_dinvL_congr hL hk ha⟩

theorem vm_dinv_setv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N)
    (x : Fin NV) (hx : x ≠ I.kv) (w : BitVec W) : DInv I (A.setv x w) M N :=
  vm_dinv_congr h (by simp [hx.symm]) (fun _ _ => rfl)

theorem I1_arrs_disj : ∀ t ∈ I1.arrs, t ∉ I0.arrs := by decide
theorem I0_arrs_disj : ∀ t ∈ I0.arrs, t ∉ I1.arrs := by decide
theorem I0_arrs_lt : ∀ t ∈ I0.arrs, t.val < 8 := by decide
theorem I1_arrs_lt : ∀ t ∈ I1.arrs, t.val < 16 := by decide

theorem vm_dinv_other01 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I1 A M N)
    (hf : DFrame I0 A A') : DInv I1 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (I1_arrs_disj t ht))

theorem vm_dinv_other10 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I0 A M N)
    (hf : DFrame I1 A A') : DInv I0 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (I0_arrs_disj t ht))

theorem dinv_kv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N) :
    A.v I.kv = BitVec.ofNat W (Nat.size N) := by
  obtain ⟨L, hL⟩ := h; exact hL.1

def InR (W : ℕ) (a : ℤ) : Prop := -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)

theorem toInt_ofInt_inR {a : ℤ} (hW : 1 ≤ W) (h : InR W a) : (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := h
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem ofInt_inj_inR {a b : ℤ} (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    (h : BitVec.ofInt W a = BitVec.ofInt W b) : a = b := by
  rw [← toInt_ofInt_inR hW ha, ← toInt_ofInt_inR hW hb, h]

theorem inR_toInt (x : BitVec W) : InR W x.toInt := ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem vmem_upd0 (hW : 1 ≤ W) (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a)
    (v : BitVec W) :
    VMem W (Function.update M0 (BitVec.ofInt W a) v) M1 =
      fun x => if x = a then v else VMem W M0 M1 x := by
  funext x
  unfold VMem
  by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
  · rw [if_pos hx, if_pos hx, Function.update_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [if_neg (fun e => hxa (ofInt_inj_inR hW hx ha e)), if_neg hxa]
  · rw [if_neg hx, if_neg hx]
    have : x ≠ a := fun e => hx (e ▸ ha)
    rw [if_neg this]

theorem vmem_inR (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a) :
    VMem W M0 M1 a = M0 (BitVec.ofInt W a) := by
  unfold VMem; obtain ⟨h1, h2⟩ := ha; rw [if_pos ⟨h1, h2⟩]

theorem vmem_word (M0 M1 : BitVec W → BitVec W) (x : BitVec W) :
    VMem W M0 M1 x.toInt = M0 x := by
  rw [vmem_inR _ _ _ (inR_toInt x), BitVec.ofInt_toInt]

def Keep (A A' : St W) (S : List (Fin NV)) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ∉ S → A'.v x = A.v x) ∧
  (∀ t : Fin NA, 8 ≤ t.val → A'.a t = A.a t) ∧ A'.e = A.e

theorem vm_vget (key dst : Fin NV) (hkey : 23 ≤ key.val) (hdst : 30 ≤ dst.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) (hw : Win W (4 * N0 + 4)) :
    Runs O (vget key dst) A (cGet * (Nat.size N0 + 1) ^ 2 + 4) (fun A' =>
      DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1 ∧ A'.v dst = M0 (A.v key) ∧ Keep A A' [dst]) := by
  have hk0 : dKEY ≠ I0.kv := by decide
  have hk1 : dKEY ≠ I1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  have a0 : DInv I0 A1 M0 N0 := vm_dinv_setv h0 _ hk0 _
  have a1 : DInv I1 A1 M1 N1 := vm_dinv_setv h1 _ hk1 _
  obtain ⟨t2, A2, E2, ⟨b0, bv, bf, -, -⟩, ht2⟩ :=
    dget_specX_stub W O I0 I0_good A1 M0 N0 a0 hw
  have b1 : DInv I1 A2 M1 N1 := vm_dinv_other01 a1 bf
  have hdk0 : dst ≠ I0.kv := by intro e; rw [e] at hdst; revert hdst; decide
  have hdk1 : dst ≠ I1.kv := by intro e; rw [e] at hdst; revert hdst; decide
  refine ⟨2 + (t2 + (2 + 0)), A2.setv dst (A2.v dVAL),
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_nil _))),
    ⟨vm_dinv_setv b0 _ hdk0 _, vm_dinv_setv b1 _ hdk1 _, ?_, ?_, ?_, ?_⟩, by omega⟩
  · simp only [St.setv_v, if_pos rfl, bv, A1, dKEY]; simp
  · intro x hx hx0 hxs
    simp only [List.mem_singleton] at hxs
    simp only [St.setv_v, if_neg hxs]
    rw [bf.1 x hx hx0]
    simp only [A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    simp only [St.setv_a]
    rw [bf.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]
    rfl
  · simp only [St.setv_e]; rw [bf.2.2.1]; rfl

theorem vm_vset (key val : Fin NV) (hkey : 23 ≤ key.val) (hval : 23 ≤ val.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
    Runs O (vset key val) A (cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N0' - isum N0) + 54)
      (fun A' => DInv I0 A' (Function.update M0 (A.v key) (A.v val)) N0' ∧ DInv I1 A' M1 N1 ∧
        Keep A A' []) := by
  have hk0 : dKEY ≠ I0.kv := by decide
  have hk1 : dKEY ≠ I1.kv := by decide
  have hi0 : dIN ≠ I0.kv := by decide
  have hi1 : dIN ≠ I1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  set A2 := A1.setv dIN (A1.v val)
  have a0 : DInv I0 A2 M0 N0 := vm_dinv_setv (vm_dinv_setv h0 _ hk0 _) _ hi0 _
  have a1 : DInv I1 A2 M1 N1 := vm_dinv_setv (vm_dinv_setv h1 _ hk1 _) _ hi1 _
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨b0, bf⟩, ht3⟩ :=
    dset_spec_stub W O I0 I0_good A2 M0 N0 a0 hw
  have hkv : A2.v dKEY = A.v key := by simp [A2, A1, dKEY, dIN]
  have hvk : val ≠ dKEY := by intro e; rw [e] at hval; revert hval; decide
  have hvv : A2.v dIN = A.v val := by simp [A2, A1, hvk]
  refine ⟨N0', hN1, hN2, 2 + (2 + (t3 + 0)), A3,
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E3
      (HExec.seqs_nil _))),
    ⟨by rw [hkv, hvv] at b0; exact b0, vm_dinv_other01 a1 bf, ?_, ?_, ?_⟩, by omega⟩
  · intro x hx hx0 _
    rw [bf.1 x hx hx0]
    simp only [A2, A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide), if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    rw [bf.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]; rfl
  · rw [bf.2.2.1]; rfl

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem Keep.trans {A B C : St W} {S T : List (Fin NV)} (h1 : Keep A B S) (h2 : Keep B C T) :
    Keep A C (S ++ T) := by
  refine ⟨fun x hx hx0 hxs => ?_, fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2, h1.2.2]⟩
  simp only [List.mem_append, not_or] at hxs
  rw [h2.1 x hx hx0 hxs.2, h1.1 x hx hx0 hxs.1]

theorem Keep.setv (A : St W) (x : Fin NV) (w : BitVec W) : Keep A (A.setv x w) [x] := by
  refine ⟨fun y _ _ hy => ?_, fun _ _ => rfl, rfl⟩
  simp only [List.mem_singleton] at hy; simp [hy]

theorem Keep.refl (A : St W) : Keep A A [] := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem vk_ne (x : Fin NV) (hx : 30 ≤ x.val) : x ≠ I0.kv ∧ x ≠ I1.kv := by
  constructor <;> (intro e; rw [e] at hx; revert hx; decide)

theorem VRel.dest {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1) :
    ∃ M0 M1 : BitVec W → BitVec W,
      DInv I0 A M0 N0 ∧ DInv I1 A M1 N1 ∧ (∀ a, mP a = VMem W M0 M1 a) := by
  obtain ⟨M0, M1, h0, h1, hm, -⟩ := h; exact ⟨M0, M1, h0, h1, hm⟩

theorem VRel.of_keep {A A' : St W} {mP mP' : ℤ → BitVec W} {pc pc' N0 N1 N0' N1' : ℕ}
    {L : List (Fin NV)} (h : VRel A mP pc N0 N1) (M0 M1 : BitVec W → BitVec W)
    (h0 : DInv I0 A' M0 N0') (h1 : DInv I1 A' M1 N1') (hm : ∀ a, mP' a = VMem W M0 M1 a)
    (hpc : A'.v vPC = BitVec.ofNat W pc') (hk : Keep A A' L)
    (hL : vRUN ∉ L ∧ vONE ∉ L ∧ vQB ∉ L) : VRel A' mP' pc' N0' N1' := by
  obtain ⟨-, -, -, -, -, -, hrun, hone, hqb, hz⟩ := h
  refine ⟨M0, M1, h0, h1, hm, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hk.1 vRUN (by decide) (by decide) hL.1]; exact hrun
  · rw [hk.1 vONE (by decide) (by decide) hL.2.1]; exact hone
  · rw [hk.1 vQB (by decide) (by decide) hL.2.2]; exact hqb
  · intro j hj; rw [hk.1 vQB (by decide) (by decide) hL.2.2] at hj; rw [hk.2.2]; exact hz j hj

theorem VFrame.of_keep {A A' : St W} {L : List (Fin NV)} (hk : Keep A A' L)
    (hL : ∀ x ∈ L, x.val < 56) (hq : vQB ∉ L) : VFrame A A' := by
  refine ⟨fun x hx => hk.1 x (by omega) (vk_ne x (by omega)).1 (fun hm => by have := hL x hm; omega),
    fun t ht => hk.2.1 t (by omega), hk.2.2, hk.1 vQB (by decide) (by decide) hq⟩

theorem setc_keep (x : Fin NV) (hx : 30 ≤ x.val) (c : ℤ) {A : St W} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 : ℕ} (h0 : DInv I0 A M0 N0) (h1 : DInv I1 A M1 N1) :
    Runs O (.setc x c) A (cC c) (fun A' => A' = A.setv x (BitVec.ofInt W c) ∧
      DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1 ∧ Keep A A' [x]) :=
  ⟨_, _, HExec.setc x c A, ⟨rfl, vm_dinv_setv h0 _ (vk_ne x hx).1 _,
    vm_dinv_setv h1 _ (vk_ne x hx).2 _, Keep.setv _ _ _⟩, le_rfl⟩

theorem pc_succ (pc : ℕ) : BitVec.ofNat W pc + 1 = BitVec.ofNat W (pc + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem vm_binop (a b c : ℤ) (op : HS) (f : BitVec W → BitVec W → BitVec W)
    (hop : ∀ A : St W, HExec O op A 1 [] (A.setv vX (f (A.v vX) (A.v vB))))
    (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b) (hc : InR W c)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB, op, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + cC c + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then f (mP b) (mP c) else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) c b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vB (by decide) (by decide) c0 c1 hw4
  set A5 := A4.setv vX (f (A4.v vX) (A4.v vB)) with hA5
  have e0 : DInv I0 A5 M0 N0 := vm_dinv_setv d0 _ (by decide) _
  have f1' : DInv I1 A5 M1 N1 := vm_dinv_setv d1 _ (by decide) _
  obtain ⟨t6, A6, E6, ⟨e6, f0, f1, k6⟩, ht6⟩ := setc_keep (O := O) vA (by decide) a e0 f1'
  obtain ⟨N0', hN1, hN2, t7, A7, E7, ⟨g0, g1, k7⟩, ht7⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) f0 f1 hw
  set A8 := A7.setv vPC (A7.v vPC + A7.v vONE) with hA8
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (1 + (t6 + (t7 + (1 + 0))))))), A8,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons (hop A4) (HExec.seqs_cons E6 (HExec.seqs_cons E7
        (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))), ?_, ?_⟩
  · have k5 : Keep A4 A5 [vX] := Keep.setv _ _ _
    have k7a := ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7)
    have kall := k7a.trans (Keep.setv A7 vPC (A7.v vPC + A7.v vONE))
    have vX2 : A2.v vX = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have vX4 : A4.v vX = mP b := by
      rw [k4.1 vX (by decide) (by decide) (by decide), k3.1 vX (by decide) (by decide) (by decide), vX2]
    have vB4 : A4.v vB = mP c := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hc]
    have hpc : A8.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A7.v vPC = A.v vPC := k7a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A7.v vONE = A.v vONE := k7a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA8, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA6 : A6.v vA = BitVec.ofInt W a := by rw [e6]; simp
    have hA6x : A6.v vX = f (mP b) (mP c) := by
      rw [e6]; simp [hA5, vX4, vB4, show vX ≠ vA by decide]
    rw [hA6, hA6x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_one (a : ℤ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, .setc vX 1, vset vA vX, .add vPC vPC vONE]) A
        (cC a + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then 1 else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨e2, b0, b1, k2⟩, ht2⟩ := setc_keep (O := O) vX (by decide) 1 a0 a1
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨g0, g1, k3⟩, ht3⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) b0 b1 hw
  set A4 := A3.setv vPC (A3.v vPC + A3.v vONE) with hA4
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (1 + 0))), A4,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3
      (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))), ?_, ?_⟩
  · have k3a := (k1.trans k2).trans k3
    have kall := k3a.trans (Keep.setv A3 vPC (A3.v vPC + A3.v vONE))
    have hpc : A4.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A3.v vPC = A.v vPC := k3a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A3.v vONE = A.v vONE := k3a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA4, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA2 : A2.v vA = BitVec.ofInt W a := by
      rw [e2, e1]; simp [show vA ≠ vX by decide]
    have hA2x : A2.v vX = 1 := by rw [e2]; simp
    rw [hA2, hA2x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · simp only [cC_1] at *; omega

theorem vm_load (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vB, vget vB vX, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then mP (mP b).toInt else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨c0, c1, cx, k3⟩, ht3⟩ := vm_vget (O := O) vB vX (by decide) (by decide) b0 b1 hw4
  obtain ⟨t4, A4, E4, ⟨e4, d0, d1, k4⟩, ht4⟩ := setc_keep (O := O) vA (by decide) a c0 c1
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have hX3 : A3.v vX = mP (mP b).toInt := by rw [cx, hB2, hm ((mP b).toInt), vmem_word]
    have hA4 : A4.v vA = BitVec.ofInt W a := by rw [e4]; simp
    have hA4x : A4.v vX = mP (mP b).toInt := by rw [e4]; simp [hX3, show vX ≠ vA by decide]
    rw [hA4, hA4x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

theorem vm_store (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, vget vA vB, .setc vA b, vget vA vX, vset vB vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = (mP a).toInt then mP b else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) b b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vX (by decide) (by decide) c0 c1 hw4
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vB vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
    have hB4 : A4.v vB = mP a := by
      rw [k4.1 vB (by decide) (by decide) (by decide), k3.1 vB (by decide) (by decide) (by decide), hB2]
    have hX4 : A4.v vX = mP b := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hb]
    rw [hB4, hX4, show Function.update M0 (mP a) (mP b) =
      Function.update M0 (BitVec.ofInt W (mP a).toInt) (mP b) by simp, vmem_upd0 hW _ _ _ (inR_toInt _)]
    by_cases hx : x = (mP a).toInt <;> simp [hx, hm]
  · omega

theorem vm_bltz (a : ℤ) (target : ℕ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    Runs O (seqs [.setc vA a, vget vA vX,
          .ite vX (.setc vPC (target : ℤ)) (.add vPC vPC vONE)]) A
        (cC a + cC (target : ℤ) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100)
        (fun A' => VRel A' mP (if (mP a).toInt < 0 then target else pc + 1) N0 N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  have hX2 : A2.v vX = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
  have k2a := k1.trans k2
  have p2 : A2.v vPC = A.v vPC := k2a.1 vPC (by decide) (by decide) (by decide)
  have o2 : A2.v vONE = A.v vONE := k2a.1 vONE (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  by_cases hneg : (mP a).toInt < 0
  · set A3 := A2.setv vPC (BitVec.ofInt W (target : ℤ)) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (BitVec.ofInt W (target : ℤ)))
    refine ⟨t1 + (t2 + ((cC (target : ℤ) + 1) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteT _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.setc _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_pos hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp [hA3]
  · set A3 := A2.setv vPC (A2.v vPC + A2.v vONE) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (A2.v vPC + A2.v vONE))
    refine ⟨t1 + (t2 + ((1 + 5) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteF _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.add _ _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_neg hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp only [hA3, St.setv_v, if_pos rfl, p2, o2, hp, ho, pc_succ, if_true]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem HExec.cast {s : HS} {A A' : St W} {t t' : ℕ} {tr tr' : List IntegerQuery}
    (h : HExec O s A t tr A') (ht : t = t') (htr : tr = tr') : HExec O s A t' tr' A' := by
  subst ht htr; exact h

def Same (A B : St W) : Prop := B.a = A.a ∧ B.e = A.e ∧ ∀ x, x ≠ vE → x ≠ vDIS → B.v x = A.v x

theorem Same.trans {A B C : St W} (h1 : Same A B) (h2 : Same B C) : Same A C :=
  ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], fun x a b => by rw [h2.2.2 x a b, h1.2.2 x a b]⟩

theorem VRel.same {A B : St W} {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1)
    (hs : Same A B) : VRel B m pc N0 N1 := by
  obtain ⟨M0, M1, h0, h1, hm, hp, hr, ho, hq, hz⟩ := h
  have hv := hs.2.2
  refine ⟨M0, M1, vm_dinv_congr h0 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]),
    vm_dinv_congr h1 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]), hm,
    by rw [hv _ (by decide) (by decide)]; exact hp, by rw [hv _ (by decide) (by decide)]; exact hr,
    by rw [hv _ (by decide) (by decide)]; exact ho, by rw [hv _ (by decide) (by decide)]; exact hq, ?_⟩
  intro j hj; rw [hv vQB (by decide) (by decide)] at hj; rw [hs.2.1]; exact hz j hj

theorem VFrame.same {A B : St W} (hs : Same A B) : VFrame A B :=
  ⟨fun x hx => hs.2.2 x (fun e => by rw [e] at hx; revert hx; decide)
      (fun e => by rw [e] at hx; revert hx; decide),
    fun t _ => by rw [hs.1], hs.2.1, hs.2.2 _ (by decide) (by decide)⟩

theorem VFrame.trans {A B C : St W} (h1 : VFrame A B) (h2 : VFrame B C) : VFrame A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2.1, h1.2.2.1], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem toInt_ofNat_small (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [show BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) by simp]
  exact toInt_ofInt_inR hW ⟨by have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
                               omega, by exact_mod_cast hk⟩

theorem toInt_m1 (hW : 1 ≤ W) : (BitVec.ofNat W 0 - 1 : BitVec W).toInt = -1 := by
  rw [show (BitVec.ofNat W 0 - 1 : BitVec W) = BitVec.ofInt W (-1) by
    rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, show BitVec.ofNat W 0 = BitVec.ofInt W 0 by simp,
      sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; rfl]
  exact toInt_ofInt_inR hW ⟨by
    have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
    omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
              omega⟩

theorem chain_disp (hW : 1 ≤ W) : ∀ (L : List WordInstruction) (k : ℕ) (ins : WordInstruction),
    L[k]? = some ins → k < 2 ^ (W - 1) → ∀ A : St W, A.v vDIS = BitVec.ofNat W k → A.v vONE = 1 →
    ∃ B, Same A B ∧ ∀ t tr B', HExec O (block ins) B t tr B' →
      HExec O (chain L) A (t + 8 * k + 2) tr B'
  | [], k, ins, h, _, _, _, _ => by simp at h
  | i :: rest, 0, ins, h, _, A, hd, ho => by
    simp at h; subst h
    refine ⟨A.setv vE (A.v vDIS - A.v vONE), ⟨rfl, rfl, fun x hx _ => by simp [hx]⟩,
      fun t tr B' hB => ?_⟩
    have hneg : ((A.setv vE (A.v vDIS - A.v vONE)).v vE).toInt < 0 := by
      simp only [St.setv_v, if_true, hd, ho, toInt_m1 hW]; omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _)
      (HExec.iteT _ _ _ _ _ _ _ hneg hB)).cast (by omega) (by simp)
  | i :: rest, k + 1, ins, h, hk, A, hd, ho => by
    simp only [List.getElem?_cons_succ] at h
    have hE : A.v vDIS - A.v vONE = BitVec.ofNat W k := by
      rw [hd, ho, ← pc_succ, add_sub_cancel_right]
    set A1 := A.setv vE (A.v vDIS - A.v vONE) with hA1
    set A2 := A1.setv vDIS (A1.v vE) with hA2
    obtain ⟨B, hs, hB⟩ := chain_disp hW rest k ins h (by omega) A2
      (by simp [hA2, hA1, hE]) (by simp [hA2, hA1, ho, show vONE ≠ vDIS by decide,
        show vONE ≠ vE by decide])
    refine ⟨B, Same.trans (B := A2) ⟨rfl, rfl, fun x a b => by simp [hA2, hA1, a, b]⟩ hs,
      fun t tr B' hb => ?_⟩
    have hnn : ¬ (A1.v vE).toInt < 0 := by
      simp only [hA1, St.setv_v, if_true, hE, toInt_ofNat_small hW (show k < 2 ^ (W - 1) by omega)]
      omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _) (HExec.iteF _ _ _ _ _ _ _ hnn
      (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)))).cast
      (by ring) (by simp)

def insC : WordInstruction → ℕ
  | .scalar (.one a) => cC a
  | .scalar (.add a b c) => cC a + cC b + cC c
  | .scalar (.sub a b c) => cC a + cC b + cC c
  | .scalar (.mul a b c) => cC a + cC b + cC c
  | .scalar (.load a b) => cC a + cC b
  | .scalar (.store a b) => cC a + cC b
  | .scalar (.bltz a t) => cC a + cC (t : ℤ)
  | .scalar .accept => cC 0
  | .scalar .reject => 0
  | .flow r s => cC r + cC s

def InsGood (W : ℕ) : WordInstruction → Prop
  | .scalar (.one a) => InR W a
  | .scalar (.add a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.sub a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.mul a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.load a b) => InR W a ∧ InR W b
  | .scalar (.store a b) => InR W a ∧ InR W b
  | .scalar (.bltz a _) => InR W a
  | .scalar .accept => True
  | .scalar .reject => True
  | .flow r s => InR W r ∧ InR W s

theorem isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem vm_scalar (hW : 1 ≤ W) (i : Instr) (hg : InsGood W (.scalar i)) {pc pc' : ℕ}
    {m m' : ℤ → BitVec W} (hs : scalarNext i pc m = some (pc', m')) {A : St W} {N0 N1 : ℕ}
    (h : VRel A m pc N0 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0' t A', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧ HExec O (block (.scalar i)) A t [] A' ∧
      VRel A' m' pc' N0' N1 ∧ VFrame A A' ∧
      t + cIns * isum N0 ≤ insC (.scalar i) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100 +
        cIns * isum N0' := by
  cases i with
  | one a =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_one (O := O) a hW hg h hw
    have := isum_mono h1
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | add a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.add vX vX vB) (· + ·) (fun A => HExec.add _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | sub a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.sub vX vX vB) (· - ·) (fun A => HExec.sub _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | mul a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.mul vX vX vB) (· * ·) (fun A => HExec.mul _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | load a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_load (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | store a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_store (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | bltz a target =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨t, A', E, ⟨hr, hf⟩, ht⟩ := vm_bltz (O := O) a target hW hg h hw
    refine ⟨N0, t, A', le_rfl, by omega, E, hr, hf, ?_⟩
    simp only [insC]; omega
  | accept => simp [scalarNext] at hs
  | reject => simp [scalarNext] at hs

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV
theorem flowBlock_spec_stub : FlowBlockSpec := flowBlock_spec
end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def KP (P : WordProgram) : ℕ := 8 * P.length + 200 + (P.map insC).sum

def VOut (A : St W) (m : ℤ → BitVec W) (N0 N1 : ℕ) : Prop :=
  ∃ M0 M1 : BitVec W → BitVec W,
    DInv I0 A M0 N0 ∧ DInv I1 A M1 N1 ∧ (∀ a, m a = VMem W M0 M1 a) ∧ A.v vONE = 1 ∧
    0 ≤ (A.v vQB).toInt ∧ ∀ j, (A.v vQB).toInt.toNat ≤ j → A.e j = 0

theorem vm_disp (hW : 1 ≤ W) (P : WordProgram) (hlen : P.length < 2 ^ (W - 1)) {A : St W}
    {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1) {ins : WordInstruction}
    (hi : P[pc]? = some ins) :
    ∃ B, VRel B m pc N0 N1 ∧ VFrame A B ∧ pc < P.length ∧ ins ∈ P ∧
      ∀ t tr B', HExec O (block ins) B t tr B' →
        HExec O (.seq (.mov vDIS vPC) (chain P)) A (2 + (t + 8 * pc + 2)) tr B' := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  have hmem : ins ∈ P := List.mem_iff_getElem?.mpr ⟨pc, hi⟩
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  set A1 := A.setv vDIS (A.v vPC) with hA1
  have s1 : Same A A1 := ⟨rfl, rfl, fun x _ hx => by simp [hA1, hx]⟩
  obtain ⟨B, hs, hB⟩ := chain_disp (O := O) hW P pc ins hi (by omega) A1 (by simp [hA1, hp])
    (by simp [hA1, ho, show vONE ≠ vDIS by decide])
  refine ⟨B, h.same (s1.trans hs), VFrame.same (s1.trans hs), hlt, hmem, fun t tr B' hb => ?_⟩
  exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)).cast rfl (by simp)

theorem win_mono {a b : ℕ} (h : a ≤ b) (hw : Win W b) : Win W a := by unfold Win at *; omega

theorem insC_le {P : WordProgram} {ins : WordInstruction} (h : ins ∈ P) :
    insC ins ≤ (P.map insC).sum := List.le_sum_of_mem (List.mem_map_of_mem h)

theorem vm_run (hW : 1 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (Nmax QB : ℕ) (hB : VBound W Nmax QB) :
    ∀ pc m time trace out, WordRun P O pc m time trace out →
    ∀ (A : St W) (N0 N1 : ℕ), VRel A m pc N0 N1 → (A.v vQB).toInt.toNat = QB →
      N0 + N1 + time ≤ Nmax →
      ∃ t A' N0' N1', HExec O (vmLoop P) A t trace A' ∧ VOut A' out N0' N1' ∧ VFrame A A' ∧
        N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ Nmax ∧
        t + cIns * (isum N0 + isum N1) ≤
          time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) + cIns * (isum N0' + isum N1') := by
  have hrun : ∀ (A : St W) (m : ℤ → BitVec W) (pc N0 N1 : ℕ), VRel A m pc N0 N1 →
      (A.v vRUN).toInt < 0 := by
    intro A m pc N0 N1 h
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := h
    rw [hr, toInt_ofInt_inR hW ⟨by
      have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
      omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
                omega⟩]; omega
  have hKP : ∀ ins ∈ P, 8 * P.length + 200 + insC ins ≤ KP P := by
    intro ins hi; have := insC_le hi; unfold KP; omega
  intro pc m time trace out hr
  induction hr with
  | halt pc m h =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    set B' := B.setv vRUN (BitVec.ofInt W 0) with hB'
    have E1 := hE _ _ _ (HExec.setc vRUN 0 B)
    have hstop : ¬ (B'.v vRUN).toInt < 0 := by simp [hB']
    refine ⟨_, B', N0, N1, HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) E1
        (HExec.loopF _ _ _ hstop), ?_, ?_, le_rfl, le_rfl, by omega, ?_⟩
    · obtain ⟨M0, M1, h0, h1, hm, -, -, ho, hq0, hz⟩ := hvB
      exact ⟨M0, M1, vm_dinv_setv h0 _ (by decide) _, vm_dinv_setv h1 _ (by decide) _, hm,
        by simp [hB', ho, show vONE ≠ vRUN by decide],
        by simp [hB', show vQB ≠ vRUN by decide, hq0],
        by simpa [hB', show vQB ≠ vRUN by decide] using hz⟩
    · refine hfB.trans ⟨fun x hx => ?_, fun _ _ => rfl, rfl, by simp [hB', show vQB ≠ vRUN by decide]⟩
      have : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
      simp [hB', this]
    · have := hKP _ hmem
      rw [cC_0]; omega
  | scalar pc pc' m m' out time trace i h step rest ih =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    have hw : Win W (4 * N0 + 8) := win_mono (by omega) hB.1
    obtain ⟨N0'', t1, A2, hN1, hN2, E1, hv2, hf2, ht1⟩ :=
      vm_scalar (O := O) hW i (hP _ hmem) step hvB hw
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hfB.2.2.2, hq]
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, h1, h2, h3, ht2⟩ :=
      ih A2 N0'' N1 hv2 hq2 (by omega)
    refine ⟨_, A3, N0', N1', (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1)
        E2).cast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, h2, h3, ?_⟩
    have hk := hKP _ hmem
    have hs : (Nat.size N0 + 1) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 ≤ Nmax by omega); omega) 2
    have hs2 : cGet * (Nat.size N0 + 1) ^ 2 ≤ cGet * (Nat.size Nmax + 2) ^ 2 :=
      Nat.mul_le_mul_left _ hs
    rw [add_mul, one_mul]
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize cGet * (Nat.size N0 + 1) ^ 2 = g at *
    unfold cFlow
    generalize (Nat.size Nmax + 2) ^ 2 = S at *
    simp only [cGet, cIns] at *
    omega
  | flow pc m out time trace req resp h valid rest ih =>
    intro A N0 N1 hv hq hN
    obtain ⟨B, hvB, hfB, hlt, hmem, hE⟩ := vm_disp (O := O) hW P hlen hv h
    have hg : InR W req ∧ InR W resp := hP _ hmem
    set c := 4 + 4 * (readQuery m req).graph.arcs.length + 2 * (readQuery m req).graph.n with hc
    have hqB : (B.v vQB).toInt.toNat = QB := by rw [hfB.2.2.2, hq]
    have hbd : VBound W (N0 + N1 + c) (B.v vQB).toInt.toNat := by
      rw [hqB]; obtain ⟨b1, b2⟩ := hB; exact ⟨win_mono (by omega) b1, by omega⟩
    obtain ⟨N0'', N1'', t1, A2, hN1, hN2, hN3, E1, hv2, hf2, ht1⟩ :=
      flowBlock_spec_stub W O req resp hg.1.1 hg.1.2 hg.2.1 hg.2.2 B m pc N0 N1 hvB valid hbd
    have hq2 : (A2.v vQB).toInt.toNat = QB := by rw [hf2.2.2.2, hqB]
    obtain ⟨t2, A3, N0', N1', E2, ho, hf3, h1, h2, h3, ht2⟩ :=
      ih A2 N0'' N1'' hv2 hq2 (by omega)
    refine ⟨_, A3, N0', N1', (HExec.loopT _ _ _ _ _ _ _ _ _ (hrun A m pc N0 N1 hv) (hE _ _ _ E1)
        E2).cast rfl (by simp), ho, (hfB.trans hf2).trans hf3, by omega, by omega, h3, ?_⟩
    have hk := hKP _ hmem
    simp only [insC] at hk
    have hc4 : 4 ≤ c := by omega
    have hs : (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ (Nat.size Nmax + 2) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.size_le_size (show N0 + N1 + c ≤ Nmax by omega); omega) 2
    have e1 : cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 ≤ c * (cFlow * (Nat.size Nmax + 2) ^ 2) := by
      rw [mul_comm cFlow c, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    have e2 : KP P ≤ c * KP P := Nat.le_mul_of_pos_left _ (by omega)
    have i1 := isum_mono hN1
    have i2 := isum_mono hN2
    have e3 : time + 4 + 4 * (readQuery m req).graph.arcs.length + 2 * (readQuery m req).graph.n =
        time + c := by omega
    rw [e3, add_mul, mul_add c]
    rw [← hc] at ht1
    generalize time * (KP P + cFlow * (Nat.size Nmax + 2) ^ 2) = TK at *
    generalize c * KP P = cK at *
    generalize c * (cFlow * (Nat.size Nmax + 2) ^ 2) = cF at *
    generalize cFlow * c * (Nat.size (N0 + N1 + c) + 2) ^ 2 = F at *
    simp only [cIns] at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def wN    : Fin NV := 56
def wM    : Fin NV := 57
def wL    : Fin NV := 58
def wMODE : Fin NV := 59

def lI   : Fin NV := 23
def lS   : Fin NV := 24
def lC   : Fin NV := 25
def lONE : Fin NV := 26
def lT   : Fin NV := 27
def lU   : Fin NV := 30
def lV   : Fin NV := 31

def fP   : Fin NV := 32
def fT   : Fin NV := 33
def fH   : Fin NV := 34
def fC   : Fin NV := 35
def fXT  : Fin NV := 36
def fXH  : Fin NV := 37
def fSX  : Fin NV := 38
def fSY  : Fin NV := 39
def fK   : Fin NV := 40
def fONE : Fin NV := 41
def fD   : Fin NV := 42
def fV   : Fin NV := 43
def fB   : Fin NV := 44

def aX : Fin NA := 16
def aY : Fin NA := 17

def triFwd : List HS :=
  [ .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE ]

def triRev : List HS :=
  [ .add lT lI lONE, .eget dIN lT, .mov dKEY lI, dset I0,
    .eget dIN lI, .mov dKEY lT, dset I0,
    .add lT lT lONE, .eget dIN lT, .mov dKEY lT, dset I0, .add lI lT lONE ]

def loadIn (rev : Bool) : HS :=
  seqs [ .setc lONE 1, .setc lI 0,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .eget dIN lI, .mov dKEY lI, dset I0, .add lI lI lONE,
    .mov dIN wMODE, .mov dKEY lI, dset I0, .add lI lI lONE,
    .setc lC 0, .sub lC lC wM,
    .loop lC (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) ]

def extract (arr : Fin NA) : HS :=
  seqs [ .setc lONE 1, .setc lC 0, .sub lC lC wN, .mov lI wL, .setc lU 0,
    .loop lC (seqs [ .mov dKEY lI, dget I0, .aset arr lU dVAL, .add lI lI lONE,
      .add lU lU lONE, .add lC lC lONE ]) ]

def finishG : HS :=
  seqs [ .setc fONE 1, .setc fSX 0, .setc fSY 0, .setc fP 3, .setc fK 0, .sub fK fK wM,
    .loop fK (seqs [ .eget fT fP, .add fP fP fONE, .eget fH fP, .add fP fP fONE,
      .eget fC fP, .add fP fP fONE,
      .aget fXT aX fT, .aget fXH aX fH, .sub fD fXT fXH, .ite fD (.add fSX fSX fC) .skip,
      .aget fXT aY fT, .aget fXH aY fH, .sub fD fXH fXT, .ite fD (.add fSY fSY fC) .skip,
      .add fK fK fONE ]),
    .sub fD fSY fSX,
    .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .ite fD
      (.loop fK (seqs [ .aget fXT aY fV, .sub fB fONE fXT, .eset fP fB, .add fP fP fONE,
        .add fV fV fONE, .add fK fK fONE ]))
      (.loop fK (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE,
        .add fV fV fONE, .add fK fK fONE ])) ]

def finishR : HS :=
  seqs [ .setc fONE 1, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .loop fK (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE, .add fV fV fONE,
      .add fK fK fONE ]) ]

variable {W : ℕ}

def srcIdx (rev : Bool) (i : ℕ) : ℕ :=
  if rev = true ∧ 3 ≤ i ∧ (i - 3) % 3 = 0 then i + 1
  else if rev = true ∧ 3 ≤ i ∧ (i - 3) % 3 = 1 then i - 1 else i

def loadWord (rev : Bool) (A : St W) (i : ℕ) : BitVec W :=
  if i = 2 then A.v wMODE else A.e (srcIdx rev i)

def LoadMap (rev : Bool) (A : St W) (L : ℕ) : BitVec W → BitVec W :=
  fun k => if 0 ≤ k.toInt ∧ k.toInt < L then loadWord rev A k.toInt.toNat else 0

def WFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v I1.kv = A.v I1.kv ∧
  (∀ t : Fin NA, 8 ≤ t.val → A'.a t = A.a t) ∧ A'.e = A.e

def XFrame (arr : Fin NA) (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v I1.kv = A.v I1.kv ∧
  (∀ t : Fin NA, 8 ≤ t.val → t ≠ arr → A'.a t = A.a t) ∧ A'.e = A.e

def LoadSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (rev : Bool) (A : St W) (m : ℕ),
    DInv I0 A (fun _ => 0) 0 → A.v wM = BitVec.ofNat W m → Win W (8 * (3 + 3 * m) + 8) →
    ∃ N, N ≤ 3 + 3 * m ∧
      Runs O (loadIn rev) A
        ((3 + 3 * m) * (cGet * (Nat.size (3 + 3 * m) + 1) ^ 2 + 100) + cIns * isum N + 100)
        (fun A' => DInv I0 A' (LoadMap rev A (3 + 3 * m)) N ∧ WFrame A A')

def ExtractSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (arr : Fin NA), 16 ≤ arr.val →
    ∀ (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ), DInv I0 A M N →
      A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L →
      Win W (4 * N + 4) → Win W n → L + n + 1 < 2 ^ (W - 1) →
      Runs O (extract arr) A (n * (cGet * (Nat.size N + 1) ^ 2 + 100) + 20)
        (fun A' => DInv I0 A' M N ∧ (∀ v < n, A'.a arr v = M (BitVec.ofNat W (L + v))) ∧
          XFrame arr A A')

def sumIn (as : List IntegerArc) (X : Finset ℕ) : ℕ :=
  (as.map fun e => if e.tail ∉ X ∧ e.head ∈ X then e.capacity else 0).sum

def sumOut (as : List IntegerArc) (Y : Finset ℕ) : ℕ :=
  (as.map fun e => if e.tail ∈ Y ∧ e.head ∉ Y then e.capacity else 0).sum

def FinishGSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : St W) (n L : ℕ) (as : List IntegerArc)
    (X Y : Finset ℕ),
    A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L → A.v wM = BitVec.ofNat W as.length →
    L = 3 + 3 * as.length →
    (∀ j (h : j < as.length), A.e (3 + 3 * j) = BitVec.ofNat W as[j].tail ∧
      A.e (4 + 3 * j) = BitVec.ofNat W as[j].head ∧ A.e (5 + 3 * j) = BitVec.ofNat W as[j].capacity) →
    (∀ e ∈ as, e.tail < n ∧ e.head < n) →
    (∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0)) →
    (∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0)) →
    Win W n → (as.map IntegerArc.capacity).sum < 2 ^ (W - 2) → L + n + 1 < 2 ^ (W - 1) →
    Runs O finishG A (300 * (as.length + n) + 300)
      (fun A' => ∀ j : ℕ, A'.e j =
        if L ≤ j ∧ j < L + n then
          BitVec.ofNat W (if j - L ∈ (if sumIn as X ≤ sumOut as Y then X else Finset.range n \ Y)
            then 1 else 0)
        else A.e j)

def FinishRSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (A : St W) (n L : ℕ),
    A.v wN = BitVec.ofNat W n → A.v wL = BitVec.ofNat W L → Win W n → L + n + 1 < 2 ^ (W - 1) →
    Runs O finishR A (100 * n + 100)
      (fun A' => ∀ j : ℕ, A'.e j = if L ≤ j ∧ j < L + n then A.a aX (j - L) else A.e j)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def wl_RP (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (N0 c : ℕ)
    (Post : St W → ℕ → Prop) : Prop :=
  ∃ t A' N', HExec O s A t [] A' ∧ Post A' N' ∧ t + cIns * isum N0 ≤ c + cIns * isum N'

theorem wl_RP.cons {s : HS} {r : List HS} {A : St W} {N0 c1 c2 : ℕ}
    {P1 P2 : St W → ℕ → Prop} (h1 : wl_RP O s A N0 c1 P1)
    (h2 : ∀ A1 N1, P1 A1 N1 → wl_RP O (seqs r) A1 N1 c2 P2) :
    wl_RP O (seqs (s :: r)) A N0 (c1 + c2) P2 := by
  obtain ⟨t1, A1, N1, E1, p1, h1⟩ := h1
  obtain ⟨t2, A2, N2, E2, p2, h2⟩ := h2 A1 N1 p1
  exact ⟨t1 + t2, A2, N2, HExec.seqs_cons E1 E2, p2, by omega⟩

theorem wl_RP.nil {A : St W} {N0 : ℕ} {P : St W → ℕ → Prop} (h : P A N0) :
    wl_RP O (seqs []) A N0 0 P :=
  ⟨0, A, N0, HExec.seqs_nil A, h, by omega⟩

theorem wl_RP.step {s : HS} {r : List HS} {A A1 : St W} {t N0 c2 : ℕ}
    {P2 : St W → ℕ → Prop} (h : HExec O s A t [] A1) (h2 : wl_RP O (seqs r) A1 N0 c2 P2) :
    wl_RP O (seqs (s :: r)) A N0 (t + c2) P2 := by
  obtain ⟨t2, A2, N2, E2, p2, h2⟩ := h2
  exact ⟨t + t2, A2, N2, HExec.seqs_cons h E2, p2, by omega⟩

theorem wl_RP.le {s : HS} {A : St W} {N0 c c' : ℕ} {P : St W → ℕ → Prop}
    (h : wl_RP O s A N0 c P) (hc : c ≤ c') : wl_RP O s A N0 c' P := by
  obtain ⟨t, A', N', E, p, h⟩ := h
  exact ⟨t, A', N', E, p, by omega⟩

theorem wl_isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem wl_loop (c : Fin NV) (body : HS) (M cost : ℕ) (Inv : ℕ → St W → ℕ → Prop)
    (hc : ∀ k A N, k ≤ M → Inv k A N → (A.v c).toInt = (k : ℤ) - M)
    (hstep : ∀ k, k < M → ∀ A N, Inv k A N → wl_RP O body A N cost (Inv (k + 1))) :
    ∀ A N, Inv 0 A N → wl_RP O (.loop c body) A N (M * (cost + 5) + 5) (Inv M) := by
  suffices H : ∀ j k A N, k + j = M → Inv k A N →
      wl_RP O (.loop c body) A N (j * (cost + 5) + 5) (Inv M) by
    intro A N h; exact H M 0 A N (by omega) h
  intro j
  induction j with
  | zero =>
    intro k A N hk h
    have e := hc k A N (by omega) h
    have hk' : k = M := by omega
    subst hk'
    exact ⟨5, A, N, HExec.loopF _ _ _ (by omega), h, by omega⟩
  | succ j ih =>
    intro k A N hk h
    have e := hc k A N (by omega) h
    obtain ⟨t1, A1, N1, E1, p1, h1⟩ := hstep k (by omega) A N h
    obtain ⟨t2, A2, N2, E2, p2, h2⟩ := ih (k + 1) A1 N1 (by omega) p1
    have E := HExec.loopT c body A A1 A2 t1 t2 [] [] (by omega) E1 E2
    rw [List.nil_append] at E
    refine ⟨t1 + 5 + t2, A2, N2, E, p2, ?_⟩
    rw [Nat.succ_mul]; omega

theorem wl_W1 {k : ℕ} (h : Win W k) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with e | e
  · subst e; unfold Win at h; norm_num at h; omega
  · exact e

theorem wl_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [show BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) by simp]
  exact toInt_ofInt_inR hW ⟨by have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
                               omega, by exact_mod_cast hk⟩

theorem wl_ofNat_succ (k : ℕ) : BitVec.ofNat W k + 1 = BitVec.ofNat W (k + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem wl_neg_toInt (hW : 1 ≤ W) {m : ℕ} (hm : m < 2 ^ (W - 1)) :
    (BitVec.ofInt W 0 - BitVec.ofNat W m).toInt = -(m : ℤ) := by
  rw [show BitVec.ofInt W 0 - BitVec.ofNat W m = BitVec.ofInt W (-(m : ℤ)) by
    rw [show BitVec.ofNat W m = BitVec.ofInt W (m : ℤ) by simp, sub_eq_add_neg,
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; simp]
  have hm' : (m : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hm
  have h0 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  exact toInt_ofInt_inR hW ⟨by omega, by omega⟩

theorem wl_toInt_succ (hW : 1 ≤ W) {x : BitVec W} {z : ℤ} (hx : x.toInt = z) (hz : z < 0) :
    (x + 1).toInt = z + 1 := by
  have lo := BitVec.le_toInt x
  have e : x = BitVec.ofInt W z := by rw [← hx]; simp
  rw [e, show (1 : BitVec W) = BitVec.ofInt W 1 by simp, ← BitVec.ofInt_add]
  have h0 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  exact toInt_ofInt_inR hW ⟨by omega, by omega⟩

theorem wl_loadmap_succ (hW : 1 ≤ W) (rev : Bool) (A : St W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    Function.update (LoadMap rev A k) (BitVec.ofNat W k) (loadWord rev A k) =
      LoadMap rev A (k + 1) := by
  funext key
  by_cases h : key = BitVec.ofNat W k
  · subst h; simp [LoadMap, wl_toInt_ofNat hW hk]
  · rw [Function.update_of_ne h]
    have hne : key.toInt ≠ k := fun e => h (by
      have h' : BitVec.ofInt W key.toInt = key := BitVec.ofInt_toInt
      rw [← h', e]; simp)
    unfold LoadMap
    by_cases c1 : 0 ≤ key.toInt ∧ key.toInt < (k : ℤ)
    · rw [if_pos c1, if_pos (by push_cast; omega)]
    · rw [if_neg c1, if_neg (by push_cast; omega)]

theorem wl_loadmap_zero (rev : Bool) (A : St W) : LoadMap rev A 0 = fun _ => 0 := by
  funext key; unfold LoadMap; rw [if_neg (by push_cast; omega)]

def wl_LS (rev : Bool) (A0 A : St W) (k N : ℕ) : Prop :=
  DInv I0 A (LoadMap rev A0 k) N ∧ N ≤ k ∧ A.v lONE = 1 ∧ WFrame A0 A

theorem wl_WF_of {A0 A A' : St W} (h : WFrame A0 A)
    (hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x)
    (ha : ∀ t : Fin NA, t ∉ I0.arrs → A'.a t = A.a t) (he : A'.e = A.e) : WFrame A0 A' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx => by
      rw [hv x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]; exact h1 x hx,
    by rw [hv _ (by decide) (by decide)]; exact h2,
    fun t ht => by rw [ha t (fun hm => by have := I0_arrs_lt t hm; omega)]; exact h3 t ht,
    by rw [he]; exact h4⟩

theorem wl_LS_setv {rev : Bool} {A0 A : St W} {k N : ℕ} (h : wl_LS rev A0 A k N) (x : Fin NV)
    (hx : x.val < 32) (h29 : x ≠ I1.kv) (h28 : x ≠ I0.kv) (h1 : x ≠ lONE) (w : BitVec W) :
    wl_LS rev A0 (A.setv x w) k N := by
  obtain ⟨hD, hN, hone, hF⟩ := h
  refine ⟨vm_dinv_setv hD x h28 w, hN, by simp [Ne.symm h1, hone], ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨fun y hy => ?_, by simp [Ne.symm h29, f2], fun t ht => f3 t ht, f4⟩
  have : y ≠ x := fun e => by rw [e] at hy; omega
  simp [this, f1 y hy]

theorem wl_small_ne (x : Fin NV) (hx : 23 ≤ x.val) : x ≠ dKEY ∧ x ≠ dIN := by
  constructor <;> (intro e; rw [e] at hx; revert hx; decide)

abbrev wl_G (L : ℕ) : ℕ := cGet * (Nat.size L + 1) ^ 2

theorem wl_dset {rev : Bool} {A0 A : St W} {k N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L)
    (hD : DInv I0 A (LoadMap rev A0 k) N) (hN : N ≤ k)
    (hkey : A.v dKEY = BitVec.ofNat W k) (hval : A.v dIN = loadWord rev A0 k)
    (hc : ∀ A' N', DInv I0 A' (LoadMap rev A0 (k + 1)) N' → N' ≤ k + 1 → DFrame I0 A A' →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (dset I0 :: r)) A N (wl_G L + 50 + c2) P2 := by
  have hw : Win W (4 * N + 8) := by unfold Win at hwin ⊢; omega
  have HH := dset_spec_stub W O I0 I0_good A (LoadMap rev A0 k) N hD hw
  obtain ⟨N', h1, h2, HR⟩ := HH
  obtain ⟨t, A', E, ⟨hD', hF⟩, ht⟩ := HR
  rw [hkey, hval, wl_loadmap_succ hW1 rev A0 (by unfold Win at hwin; omega)] at hD'
  obtain ⟨t2, A2, N2, E2, p2, h2'⟩ := hc A' N' hD' (by omega) hF
  refine ⟨t + t2, A2, N2, HExec.seqs_cons E E2, p2, ?_⟩
  have i1 := wl_isum_mono h1
  have s1 : cGet * (Nat.size N + 1) ^ 2 ≤ wl_G L :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := Nat.size_le_size (show N ≤ L by omega); omega) 2)
  have j1 : cIns * (isum N' - isum N) = cIns * isum N' - cIns * isum N := Nat.mul_sub _ _ _
  have j2 := Nat.mul_le_mul_left cIns i1
  generalize cGet * (Nat.size N + 1) ^ 2 = g at *
  generalize wl_G L = G at *
  generalize cIns * (isum N' - isum N) = d at *
  generalize cIns * isum N' = a at *
  generalize cIns * isum N = b at *
  omega

theorem wl_store_e {rev : Bool} {A0 A : St W} {k src N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (p q : Fin NV) (_hp : 23 ≤ p.val) (hq : 23 ≤ q.val)
    (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L) (hs : src < L)
    (hLS : wl_LS rev A0 A k N) (hpv : A.v p = BitVec.ofNat W src)
    (hqv : A.v q = BitVec.ofNat W k) (hsrc : A0.e src = loadWord rev A0 k)
    (hc : ∀ A' N', wl_LS rev A0 A' (k + 1) N' →
      (∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x) → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN p :: .mov dKEY q :: dset I0 :: r)) A N
      (1 + (2 + (wl_G L + 50 + c2))) P2 := by
  obtain ⟨hD, hN, h1, hF⟩ := hLS
  have hlt : src < 2 ^ (W - 1) := by unfold Win at hwin; omega
  have hpi : (A.v p).toInt = src := by rw [hpv, wl_toInt_ofNat hW1 hlt]
  have hnat : A.nat p = src := by simp [St.nat, hpi]
  have hqd := wl_small_ne q hq
  refine wl_RP.step (HExec.eget dIN p A (by omega)) (wl_RP.step (HExec.mov dKEY q _) ?_)
  refine wl_dset hW1 hwin hk (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN
    ?_ ?_ ?_
  · simp [hqd.2, hqv]
  · simp [show dIN ≠ dKEY by decide, hnat, ← hsrc, hF.2.2.2]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x := by
      intro x hx hx0
      rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    refine hc A' N' ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1, ?_⟩ hv
    exact wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wl_srcRev (i : ℕ) (hi : 3 ≤ i) (h : (i - 3) % 3 = 0) :
    srcIdx true i = i + 1 ∧ srcIdx true (i + 1) = i ∧ srcIdx true (i + 1 + 1) = i + 1 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [srcIdx, true_and] <;> split_ifs <;> omega

theorem wl_loadWord_ne {rev : Bool} {A0 : St W} {k : ℕ} (hk : k ≠ 2) :
    loadWord rev A0 k = A0.e (srcIdx rev k) := by simp [loadWord, hk]

theorem wl_fwd1 {rev : Bool} {A0 A : St W} {k N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hk : k < L)
    (hk2 : k ≠ 2) (hsi : srcIdx rev k = k)
    (hLS : wl_LS rev A0 A k N) (hI : A.v lI = BitVec.ofNat W k)
    (hc : ∀ A' N', wl_LS rev A0 A' (k + 1) N' → A'.v lI = BitVec.ofNat W (k + 1) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.eget dIN lI :: .mov dKEY lI :: dset I0 :: .add lI lI lONE :: r)) A N
      (1 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  refine wl_store_e lI lI (by decide) (by decide) hW1 hwin hk hk hLS hI hI ?_ ?_
  · rw [wl_loadWord_ne hk2, hsi]
  · intro A1 N1 hLS1 hv
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS1 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
    · rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS1.2.2.1, wl_ofNat_succ]
    · simp [show lC ≠ lI by decide, hv lC (by decide) (by decide)]

theorem wl_fwdV {rev : Bool} {A0 A : St W} {N L c2 : ℕ} {r : List HS}
    {P2 : St W → ℕ → Prop} (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hL : 3 ≤ L)
    (hLS : wl_LS rev A0 A 2 N) (hI : A.v lI = BitVec.ofNat W 2)
    (hc : ∀ A' N', wl_LS rev A0 A' 3 N' → A'.v lI = BitVec.ofNat W 3 →
      wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (.mov dIN wMODE :: .mov dKEY lI :: dset I0 :: .add lI lI lONE :: r)) A N
      (2 + (2 + (wl_G L + 50 + (1 + c2)))) P2 := by
  obtain ⟨hD, hN, h1, hF⟩ := hLS
  refine wl_RP.step (HExec.mov dIN wMODE A) (wl_RP.step (HExec.mov dKEY lI _) ?_)
  refine wl_dset (k := 2) hW1 hwin (by omega)
    (vm_dinv_setv (vm_dinv_setv hD _ (by decide) _) _ (by decide) _) hN ?_ ?_ ?_
  · simp [show lI ≠ dIN by decide, hI]
  · simp [show dIN ≠ dKEY by decide, loadWord, hF.1 wMODE (by decide)]
  · intro A' N' hD' hN' hDF
    have hv : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → A'.v x = A.v x := by
      intro x hx hx0; rw [hDF.1 x hx hx0]
      simp [(wl_small_ne x hx).1, (wl_small_ne x hx).2]
    have hLS' : wl_LS rev A0 A' 3 N' :=
      ⟨hD', hN', by rw [hv lONE (by decide) (by decide)]; exact h1,
        wl_WF_of hF hv (fun t ht => by rw [hDF.2.1 t ht]; rfl) (by rw [hDF.2.2.1]; rfl)⟩
    refine wl_RP.step (HExec.add _ _ _ _)
      (hc _ _ (wl_LS_setv hLS' lI (by decide) (by decide) (by decide) (by decide) _) ?_)
    rw [St.setv_v, if_pos rfl, hv lI (by decide) (by decide), hI, hLS'.2.2.1, wl_ofNat_succ]

theorem wl_rev3 {A0 A : St W} {i N L c2 : ℕ} {r : List HS} {P2 : St W → ℕ → Prop}
    (hW1 : 1 ≤ W) (hwin : Win W (8 * L + 8)) (hi3 : 3 ≤ i) (him : (i - 3) % 3 = 0)
    (hiL : i + 3 ≤ L) (hLS : wl_LS true A0 A i N) (hI : A.v lI = BitVec.ofNat W i)
    (hc : ∀ A' N', wl_LS true A0 A' (i + 3) N' → A'.v lI = BitVec.ofNat W (i + 3) →
      A'.v lC = A.v lC → wl_RP O (seqs r) A' N' c2 P2) :
    wl_RP O (seqs (triRev ++ r)) A N
      (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + c2)))))))))))) P2 := by
  simp only [triRev, List.cons_append, List.nil_append]
  obtain ⟨s1, s2, s3⟩ := wl_srcRev i hi3 him
  have one := hLS.2.2.1
  refine wl_RP.step (HExec.add lT lI lONE A) ?_
  have hLS1 := wl_LS_setv hLS lT (by decide) (by decide) (by decide) (by decide) (A.v lI + A.v lONE)
  have hT1 : (A.setv lT (A.v lI + A.v lONE)).v lT = BitVec.ofNat W (i + 1) := by
    rw [St.setv_v, if_pos rfl, hI, one, wl_ofNat_succ]
  have hI1 : (A.setv lT (A.v lI + A.v lONE)).v lI = BitVec.ofNat W i := by
    simp [show lI ≠ lT by decide, hI]
  have hC1 : (A.setv lT (A.v lI + A.v lONE)).v lC = A.v lC := by simp [show lC ≠ lT by decide]
  refine wl_store_e lT lI (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS1 hT1 hI1
    (by rw [wl_loadWord_ne (by omega), s1]) ?_
  intro A2 N2 hLS2 hv2
  refine wl_store_e (src := i) lI lT (by decide) (by decide) hW1 hwin (by omega) (by omega) hLS2
    (by rw [hv2 lI (by decide) (by decide), hI1]) (by rw [hv2 lT (by decide) (by decide), hT1])
    (by rw [wl_loadWord_ne (by omega), s2]) ?_
  intro A3 N3 hLS3 hv3
  refine wl_RP.step (HExec.add lT lT lONE A3) ?_
  have hLS4 := wl_LS_setv hLS3 lT (by decide) (by decide) (by decide) (by decide)
    (A3.v lT + A3.v lONE)
  have hT4 : (A3.setv lT (A3.v lT + A3.v lONE)).v lT = BitVec.ofNat W (i + 1 + 1) := by
    rw [St.setv_v, if_pos rfl, hv3 lT (by decide) (by decide), hv2 lT (by decide) (by decide), hT1,
      hLS3.2.2.1, wl_ofNat_succ]
  refine wl_store_e (src := i + 1 + 1) lT lT (by decide) (by decide) hW1 hwin (by omega)
    (by omega) hLS4 hT4 hT4 (by rw [wl_loadWord_ne (by omega), s3]) ?_
  intro A5 N5 hLS5 hv5
  refine wl_RP.step (HExec.add lI lT lONE A5)
    (hc _ _ (wl_LS_setv hLS5 lI (by decide) (by decide) (by decide) (by decide) _) ?_ ?_)
  · rw [St.setv_v, if_pos rfl, hv5 lT (by decide) (by decide), hT4, hLS5.2.2.1, wl_ofNat_succ]
  · simp [show lC ≠ lI by decide, hv5 lC (by decide) (by decide), show lC ≠ lT by decide,
      hv3 lC (by decide) (by decide), hv2 lC (by decide) (by decide), hC1]

def wl_Inv (rev : Bool) (A0 : St W) (m : ℕ) (j : ℕ) (A : St W) (N : ℕ) : Prop :=
  wl_LS rev A0 A (3 + 3 * j) N ∧ A.v lI = BitVec.ofNat W (3 + 3 * j) ∧
    (A.v lC).toInt = (j : ℤ) - m

theorem wl_Inv_next {rev : Bool} {A0 A : St W} {m j N : ℕ} (hW1 : 1 ≤ W) (hj : j < m)
    (hLS : wl_LS rev A0 A (3 + 3 * j + 1 + 1 + 1) N)
    (hI : A.v lI = BitVec.ofNat W (3 + 3 * j + 1 + 1 + 1)) (hC : (A.v lC).toInt = (j : ℤ) - m) :
    wl_Inv rev A0 m (j + 1) (A.setv lC (A.v lC + A.v lONE)) N := by
  have e : 3 + 3 * (j + 1) = 3 + 3 * j + 1 + 1 + 1 := by ring
  unfold wl_Inv; rw [e]
  refine ⟨wl_LS_setv hLS lC (by decide) (by decide) (by decide) (by decide) _,
    by simp [show lI ≠ lC by decide, hI], ?_⟩
  rw [St.setv_v, if_pos rfl, hLS.2.2.1, wl_toInt_succ hW1 hC (by omega)]; push_cast; ring

theorem wl_body (rev : Bool) (A0 : St W) (m L : ℕ) (hL : L = 3 + 3 * m) (hW1 : 1 ≤ W)
    (hwin : Win W (8 * L + 8)) (j : ℕ) (hj : j < m) (A : St W) (N : ℕ)
    (h : wl_Inv rev A0 m j A N) :
    wl_RP O (seqs ((if rev then triRev else triFwd) ++ [.add lC lC lONE])) A N
      (3 * wl_G L + 200) (wl_Inv rev A0 m (j + 1)) := by
  obtain ⟨hLS, hI, hC⟩ := h
  cases rev
  · rw [if_neg (by decide)]
    simp only [triFwd, List.cons_append, List.nil_append]
    refine wl_RP.le (c := 1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 +
      (wl_G L + 50 + (1 + (1 + 0))))))))))))) ?_ (by omega)
    have hs : ∀ k, srcIdx false k = k := fun k => by simp [srcIdx]
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) hLS hI (fun A1 N1 h1 hI1 hC1 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h1 hI1 (fun A2 N2 h2 hI2 hC2 => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (hs _) h2 hI2 (fun A3 N3 h3 hI3 hC3 => ?_)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC2, hC1, hC])))
  · rw [if_pos rfl]
    refine wl_RP.le (wl_rev3 (r := [.add lC lC lONE]) (c2 := 1 + 0) hW1 hwin (by omega)
      (by omega) (by omega) hLS hI (fun A3 N3 h3 hI3 hC3 => ?_)) (by omega)
    exact wl_RP.step (HExec.add _ _ _ _) (wl_RP.nil (wl_Inv_next hW1 hj h3 hI3
      (by rw [hC3, hC])))

theorem loadIn_spec : LoadSpec := by
  intro W O rev A m hD hM hwin
  have hW1 := wl_W1 hwin
  set L := 3 + 3 * m with hL
  have hmW : m < 2 ^ (W - 1) := by unfold Win at hwin; omega
  suffices H : ∃ c, c ≤ L * (cGet * (Nat.size L + 1) ^ 2 + 100) + 100 ∧
      wl_RP O (loadIn rev) A 0 c (fun A' N' => wl_LS rev A A' L N') by
    obtain ⟨c, hc, t, A', N', E, hLS, ht⟩ := H
    refine ⟨N', hLS.2.1, t, A', E, ⟨hLS.1, hLS.2.2.2⟩, ?_⟩
    have : isum 0 = 0 := by simp [isum]
    rw [this] at ht; omega
  refine ⟨cC 1 + (cC 0 + (1 + (2 + (wl_G L + 50 + (1 + (1 + (2 + (wl_G L + 50 + (1 + (2 + (2 + (wl_G L + 50 + (1 + (cC 0 + (1 + ((m * (3 * wl_G L + 200 + 5) + 5) + 0)))))))))))))))), ?le, ?main⟩
  case main =>
    unfold loadIn
    refine wl_RP.step (HExec.setc lONE 1 A) ?_
    have LS0 : wl_LS rev A (A.setv lONE (BitVec.ofInt W 1)) 0 0 := by
      refine ⟨?_, le_rfl, by simp, ?_⟩
      · rw [wl_loadmap_zero]; exact vm_dinv_setv hD _ (by decide) _
      · exact ⟨fun x hx => by
          simp [show x ≠ lONE from fun e => by rw [e] at hx; revert hx; decide],
          by simp [show I1.kv ≠ lONE by decide], fun _ _ => rfl, rfl⟩
    refine wl_RP.step (HExec.setc lI 0 _) ?_
    have LS0' := wl_LS_setv LS0 lI (by decide) (by decide) (by decide) (by decide)
      (BitVec.ofInt W 0)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) LS0' (by simp)
      (fun A3 N3 h3 hI3 _ => ?_)
    refine wl_fwd1 hW1 hwin (by omega) (by omega) (by simp [srcIdx]) h3 hI3
      (fun A4 N4 h4 hI4 _ => ?_)
    refine wl_fwdV hW1 hwin (by omega) h4 hI4 (fun A5 N5 h5 hI5 => ?_)
    refine wl_RP.step (HExec.setc lC 0 A5) ?_
    refine wl_RP.step (HExec.sub lC lC wM _) ?_
    have hInv0 : wl_Inv rev A m 0 (((A5.setv lC (BitVec.ofInt W 0))).setv lC
        ((A5.setv lC (BitVec.ofInt W 0)).v lC - (A5.setv lC (BitVec.ofInt W 0)).v wM)) N5 := by
      unfold wl_Inv; simp only [Nat.mul_zero, Nat.add_zero]
      have hS := wl_LS_setv h5 lC (by decide) (by decide) (by decide) (by decide)
        (BitVec.ofInt W 0)
      refine ⟨wl_LS_setv hS lC (by decide) (by decide) (by decide) (by decide) _,
        by simp [show lI ≠ lC by decide, hI5], ?_⟩
      have hw : A5.v wM = BitVec.ofNat W m := by rw [h5.2.2.2.1 wM (by decide), hM]
      simp only [St.setv_v, if_true, show wM ≠ lC by decide, if_false, hw]
      rw [wl_neg_toInt hW1 hmW]; push_cast; ring
    refine wl_RP.cons (wl_loop (O := O) lC _ m (3 * wl_G L + 200) (wl_Inv rev A m)
      (fun k A N _ h => h.2.2) (fun k hk B N h => wl_body rev A m L hL hW1 hwin k hk B N h)
      _ N5 hInv0) (fun A8 N8 h8 => wl_RP.nil h8.1)
  case le =>
    simp only [cC_0, cC_1, wl_G]
    have e1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) =
        3 * (cGet * (Nat.size L + 1) ^ 2) + 300 + 3 * (m * (cGet * (Nat.size L + 1) ^ 2)) +
          300 * m := by rw [hL]; ring
    have e2 : m * (3 * (cGet * (Nat.size L + 1) ^ 2) + 200 + 5) =
        3 * (m * (cGet * (Nat.size L + 1) ^ 2)) + 205 * m := by ring
    rw [e1, e2]
    generalize m * (cGet * (Nat.size L + 1) ^ 2) = X
    generalize cGet * (Nat.size L + 1) ^ 2 = G
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  exact ⟨L, by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i,
    fun i hi => by rw [epw]; exact h3 i hi, h4, h5,
    fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem wx_I0_lt : ∀ t ∈ I0.arrs, t.val < 8 := by decide

theorem wx_W {n : ℕ} (hw : Win W n) : 1 ≤ W := by
  rcases Nat.eq_zero_or_pos W with h | h
  · exfalso; unfold Win at hw
    have : 2 ^ (W - 1) = 1 := by subst h; rfl
    omega
  · exact h

theorem wx_win_lt {n : ℕ} (hw : Win W n) : n < 2 ^ (W - 1) := by unfold Win at hw; omega

theorem wx_win_mono {a b : ℕ} (h : a ≤ b) (hw : Win W b) : Win W a := by unfold Win at *; omega

theorem wx_toInt_ofInt (hW : 1 ≤ W) {a : ℤ} (h1 : -2 ^ (W - 1) ≤ a) (h2 : a < 2 ^ (W - 1)) :
    (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wx_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast]
  have h1 : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  have h2 : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) h1

theorem wx_nat_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wx_toInt_ofNat hW hk]; simp

theorem wx_ofInt_succ (z : ℤ) : BitVec.ofInt W z + 1 = BitVec.ofInt W (z + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, ← BitVec.ofInt_add]

theorem wx_ofNat_succ (k : ℕ) : BitVec.ofNat W k + 1 = BitVec.ofNat W (k + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem wx_cnt0 (n : ℕ) :
    BitVec.ofInt W 0 - BitVec.ofNat W n = BitVec.ofInt W (((0 : ℕ) : ℤ) - n) := by
  rw [← BitVec.ofInt_natCast, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1 <;> push_cast <;> ring

theorem wx_cnt_step (k n : ℕ) :
    BitVec.ofInt W ((k : ℤ) - n) + 1 = BitVec.ofInt W (((k + 1 : ℕ) : ℤ) - n) := by
  rw [wx_ofInt_succ]; congr 1 <;> push_cast <;> ring

theorem wx_cnt_toInt (hW : 1 ≤ W) {k n : ℕ} (hk : k ≤ n) (hn : n < 2 ^ (W - 1)) :
    (BitVec.ofInt W ((k : ℤ) - n)).toInt = (k : ℤ) - n := by
  have : (n : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hn
  have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact wx_toInt_ofInt hW (by omega) (by omega)

def wx_RInv (A : St W) (n L : ℕ) (k : ℕ) (B : St W) : Prop :=
  B.v fK = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v fP = BitVec.ofNat W (L + k) ∧
  B.v fV = BitVec.ofNat W k ∧ B.v fONE = 1 ∧ B.a = A.a ∧
  ∀ j : ℕ, B.e j = if L ≤ j ∧ j < L + k then A.a aX (j - L) else A.e j

theorem finishR_spec : FinishRSpec := by
  intro W O A n L hn hL hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  set A5 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fP
    ((A.setv fONE (BitVec.ofInt W 1)).v wL)).setv fV (BitVec.ofInt W 0)).setv fK
    (BitVec.ofInt W 0)) with hA5
  set A6 := A5.setv fK (A5.v fK - A5.v wN) with hA6
  have h0 : wx_RInv A n L 0 A6 := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]
      exact hL
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · simp (config := { decide := true }) only [hA6, hA5, St.setv_v, if_true, if_false]; simp
    · intro j; simp [hA6, hA5] <;> omega
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) fK
    (seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE, .add fV fV fONE, .add fK fK fONE ])
    n (cA aX + 4) (wx_RInv A n L)
    (fun k B hk hB => by rw [hB.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
      have hv0 : 0 ≤ (B.v fV).toInt := by rw [b3, wx_toInt_ofNat hW (by omega)]; omega
      have hvw : Win W (B.nat fV) := by
        unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]; exact wx_win_mono hk.le hwn
      set B1 := B.setv fXT (B.a aX (B.nat fV)) with hB1
      have hp0 : 0 ≤ (B1.v fP).toInt := by
        simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_toInt_ofNat hW (by omega)]; omega
      set B2 := B1.sete (B1.nat fP) (B1.v fXT) with hB2
      refine ⟨_, _, HExec.seqs_cons (HExec.aget _ _ _ B hv0 hvw) (HExec.seqs_cons
        (HExec.eset _ _ B1 hp0) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _))))), ?_,
        by omega⟩
      have nP : B1.nat fP = L + k := by
        unfold St.nat; simp only [hB1, St.setv_v, show fP ≠ fXT by decide, if_false]
        rw [b2, wx_nat_ofNat hW (by omega)]
      have nV : B.nat fV = k := by unfold St.nat; rw [b3, wx_nat_ofNat hW (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b1, b4, wx_cnt_step]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b2, b4, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        rw [b3, b4, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB2, hB1, St.setv_v, St.sete_v, if_true, if_false]
        exact b4
      · simp [hB2, hB1, b5]
      · intro j
        have hx : B1.v fXT = A.a aX k := by simp [hB1, nV, b5]
        simp only [St.setv_e, St.sete_e]
        rw [nP, hx, show B1.e j = B.e j from rfl, b6]
        by_cases hj : j = L + k
        · subst hj; simp
        · rw [if_neg hj]
          by_cases h1 : L ≤ j ∧ j < L + k
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (by omega)])
    A6 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
    (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
      (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))), ?_, ?_⟩
  · intro j; rw [hI.2.2.2.2.2 j]
  · have := cA_le aX
    rw [cC_1, cC_0]
    have h2 := Nat.mul_le_mul_left n (show cA aX + 4 + 5 ≤ 100 by omega)
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wx_xf_refl (arr : Fin NA) (A : St W) : XFrame arr A A :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

theorem wx_xf_trans {arr : Fin NA} {A B C : St W} (h1 : XFrame arr A B) (h2 : XFrame arr B C) :
    XFrame arr A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], by rw [h2.2.1, h1.2.1],
    fun t ht hta => by rw [h2.2.2.1 t ht hta, h1.2.2.1 t ht hta], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem wx_xf_setv (arr : Fin NA) (A : St W) (y : Fin NV) (w : BitVec W) (hy : y.val < 32)
    (hk : y ≠ I1.kv) : XFrame arr A (A.setv y w) := by
  refine ⟨fun x hx => ?_, ?_, fun _ _ _ => rfl, rfl⟩
  · have : x ≠ y := fun e => by subst e; omega
    simp [this]
  · simp [Ne.symm hk]

theorem wx_xf_seta (arr : Fin NA) (A : St W) (k : ℕ) (w : BitVec W) :
    XFrame arr A (A.seta arr k w) := by
  refine ⟨fun _ _ => rfl, rfl, fun t _ hta => ?_, rfl⟩
  funext l; simp [hta]

theorem wx_xf_dframe (arr : Fin NA) {A B : St W} (h : DFrame I0 A B) : XFrame arr A B := by
  refine ⟨fun x hx => h.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
    h.1 _ (by decide) (by decide), fun t ht _ => h.2.1 t (fun hm => ?_), h.2.2.1⟩
  have := wx_I0_lt t hm; omega

def wx_XInv (arr : Fin NA) (A : St W) (M : BitVec W → BitVec W) (N n L : ℕ) (k : ℕ)
    (B : St W) : Prop :=
  DInv I0 B M N ∧ B.v lC = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v lI = BitVec.ofNat W (L + k) ∧
  B.v lU = BitVec.ofNat W k ∧ B.v lONE = 1 ∧
  (∀ v < k, B.a arr v = M (BitVec.ofNat W (L + v))) ∧ XFrame arr A B

theorem extract_spec : ExtractSpec := by
  intro W O arr harr A M N n L hD hn hL hw4 hwn hLn
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  have harr0 : arr ∉ I0.arrs := fun hm => by have := wx_I0_lt arr hm; omega
  set A2 := (A.setv lONE (BitVec.ofInt W 1)).setv lC (BitVec.ofInt W 0) with hA2
  set A3 := A2.setv lC (A2.v lC - A2.v wN) with hA3
  set A4 := A3.setv lI (A3.v wL) with hA4
  set A5 := A4.setv lU (BitVec.ofInt W 0) with hA5
  have h0 : wx_XInv arr A M N n L 0 A5 := by
    refine ⟨wx_dinv_congr hD ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, fun v hv => absurd hv (by omega), ?_⟩
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      rw [hL]; rfl
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · simp (config := { decide := true }) only [hA5, hA4, hA3, hA2, St.setv_v, if_true, if_false]
      simp
    · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans
        (wx_xf_setv arr _ lONE _ (by decide) (by decide)) (wx_xf_setv arr _ lC _ (by decide) (by decide)))
        (wx_xf_setv arr _ lC _ (by decide) (by decide))) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
        (wx_xf_setv arr _ lU _ (by decide) (by decide))
  obtain ⟨tl, A', El, hI, htl⟩ := hloop_count' (O := O) lC
    (seqs [ .mov dKEY lI, dget I0, .aset arr lU dVAL, .add lI lI lONE,
      .add lU lU lONE, .add lC lC lONE ])
    n (cGet * (Nat.size N + 1) ^ 2 + 35) (wx_XInv arr A M N n L)
    (fun k B hk hB => by rw [hB.2.1]; exact wx_cnt_toInt hW hk hnlt)
    (fun k hk B hB => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hB
      set B1 := B.setv dKEY (B.v lI) with hB1
      have d1 : DInv I0 B1 M N := wx_dinv_congr b0 (by simp (config := { decide := true }) [hB1])
        (fun _ _ => rfl)
      obtain ⟨t2, B2, E2, ⟨d2, hval, hfr⟩, ht2⟩ := dget_spec W O I0 I0_good B1 M N d1 hw4
      have kp : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ≠ dKEY → B2.v x = B.v x := by
        intro x hx hx0 hxk; rw [hfr.1 x hx hx0]; simp [hB1, hxk]
      have u2 : B2.v lU = BitVec.ofNat W k := by rw [kp lU (by decide) (by decide) (by decide), b3]
      have hu0 : 0 ≤ (B2.v lU).toInt := by rw [u2, wx_toInt_ofNat hW (by omega)]; omega
      have nU : B2.nat lU = k := by unfold St.nat; rw [u2, wx_nat_ofNat hW (by omega)]
      have huw : Win W (B2.nat lU) := by rw [nU]; exact wx_win_mono hk.le hwn
      set B3 := B2.seta arr (B2.nat lU) (B2.v dVAL) with hB3
      refine ⟨_, _, HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.aset _ _ _ B2 hu0 huw) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
          (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_,
        by have := cA_le arr; omega⟩
      have i2 : B2.v lI = BitVec.ofNat W (L + k) := by rw [kp lI (by decide) (by decide) (by decide), b2]
      have o2 : B2.v lONE = 1 := by rw [kp lONE (by decide) (by decide) (by decide), b4]
      have c2 : B2.v lC = BitVec.ofInt W ((k : ℤ) - n) := by
        rw [kp lC (by decide) (by decide) (by decide), b1]
      have v2 : B2.v dVAL = M (BitVec.ofNat W (L + k)) := by rw [hval]; simp [hB1, b2]
      have a2 : ∀ v, B2.a arr v = B.a arr v := fun v => by rw [hfr.2.1 arr harr0]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine wx_dinv_congr d2 ?_ ?_
        · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        · intro t ht
          have : t ≠ arr := fun e => harr0 (e ▸ ht)
          funext l; simp [this]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [c2, o2, wx_cnt_step]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [i2, o2, wx_ofNat_succ]; rfl
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        rw [u2, o2, wx_ofNat_succ]
      · simp (config := { decide := true }) only [hB3, St.setv_v, St.seta_v, if_true, if_false]
        exact o2
      · intro v hv
        simp only [St.setv_a, hB3, St.seta_a, nU, true_and]
        by_cases hvk : v = k
        · subst hvk; rw [if_pos rfl, v2]
        · rw [if_neg hvk, a2, b5 v (by omega)]
      · exact wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans (wx_xf_trans b6
          (wx_xf_setv arr _ dKEY _ (by decide) (by decide))) (wx_xf_dframe arr hfr))
          (wx_xf_seta arr _ _ _)) (wx_xf_setv arr _ lI _ (by decide) (by decide)))
          (wx_xf_setv arr _ lU _ (by decide) (by decide)))
          (wx_xf_setv arr _ lC _ (by decide) (by decide)))
    A5 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
    (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons El (HExec.seqs_nil _)))))),
    ⟨hI.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2⟩, ?_⟩
  rw [cC_1, cC_0]
  have h2 := Nat.mul_le_mul_left n
    (show cGet * (Nat.size N + 1) ^ 2 + 35 + 5 ≤ cGet * (Nat.size N + 1) ^ 2 + 100 by omega)
  omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_toInt_ofNat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hk' : (k : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hk
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem wf_nat (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt.toNat = k := by
  rw [wf_toInt_ofNat hW hk]; simp

theorem wf_sub (hW : 1 ≤ W) {a b : ℕ} (ha : a < 2 ^ (W - 1)) (hb : b < 2 ^ (W - 1)) :
    (BitVec.ofNat W a - BitVec.ofNat W b).toInt = (a : ℤ) - b := by
  rw [toInt_sub_same_sign, wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]
  rw [wf_toInt_ofNat hW ha, wf_toInt_ofNat hW hb]; omega

theorem wf_succ (k : ℕ) : BitVec.ofNat W k + BitVec.ofNat W 1 = BitVec.ofNat W (k + 1) :=
  (BitVec.ofNat_add k 1).symm

theorem wf_ofInt_nat (k : ℕ) : BitVec.ofInt W (k : ℤ) = BitVec.ofNat W k := BitVec.ofInt_natCast W k

theorem wf_cons {s : HS} {r : List HS} {A A1 : St W} {t1 c2 : ℕ} {P : St W → Prop}
    (h1 : HExec O s A t1 [] A1) (h2 : Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (t1 + c2) P := by
  obtain ⟨t2, A2, E2, p, ht⟩ := h2
  exact ⟨t1 + t2, A2, HExec.seqs_cons h1 E2, p, by omega⟩

theorem wf_consR {s : HS} {r : List HS} {A : St W} {c1 c2 : ℕ} {P1 P : St W → Prop}
    (h1 : Runs O s A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O (seqs r) A1 c2 P) :
    Runs O (seqs (s :: r)) A (c1 + c2) P := Runs.seq h1 h2

theorem wf_nil {A : St W} {P : St W → Prop} (h : P A) : Runs O (seqs []) A 0 P :=
  ⟨0, A, HExec.seqs_nil A, h, le_rfl⟩

theorem wf_setv_same (A : St W) (x : Fin NV) : A.setv x (A.v x) = A := by
  cases A; simp [St.setv]

theorem wf_ite_add (x y d : Fin NV) (A : St W) :
    Runs O (.ite d (.add x x y) .skip) A 5
      (· = A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) := by
  by_cases h : (A.v d).toInt < 0
  · exact (Runs.iteT' h (Runs.prim (HExec.add x x y A))).mono (by norm_num)
      (fun B hB => by rw [hB, if_pos h])
  · exact (Runs.iteF' h (Runs.skip A)).mono le_rfl (fun B hB => by rw [hB, if_neg h, wf_setv_same])

theorem wf_cons_ite (x y d : Fin NV) {r : List HS} {A : St W} {c2 : ℕ} {P : St W → Prop}
    (h2 : Runs O (seqs r) (A.setv x (if (A.v d).toInt < 0 then A.v x + A.v y else A.v x)) c2 P) :
    Runs O (seqs (.ite d (.add x x y) .skip :: r)) A (5 + c2) P :=
  Runs.seq (wf_ite_add x y d A) (fun A1 h => by subst h; exact h2)

theorem wf_sumIn_succ (as : List IntegerArc) (X : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumIn (as.take (k + 1)) X = sumIn (as.take k) X +
      (if as[k].tail ∉ X ∧ as[k].head ∈ X then as[k].capacity else 0) := by
  unfold sumIn
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumOut_succ (as : List IntegerArc) (Y : Finset ℕ) (k : ℕ) (hk : k < as.length) :
    sumOut (as.take (k + 1)) Y = sumOut (as.take k) Y +
      (if as[k].tail ∈ Y ∧ as[k].head ∉ Y then as[k].capacity else 0) := by
  unfold sumOut
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem wf_sumIn_le (as : List IntegerArc) (X : Finset ℕ) :
    sumIn as X ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumIn
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_sumOut_le (as : List IntegerArc) (Y : Finset ℕ) :
    sumOut as Y ≤ (as.map IntegerArc.capacity).sum := by
  unfold sumOut
  induction as with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega

theorem wf_cap_take (as : List IntegerArc) (k : ℕ) :
    ((as.take k).map IntegerArc.capacity).sum ≤ (as.map IntegerArc.capacity).sum := by
  have := congrArg (fun l => (l.map IntegerArc.capacity).sum) (List.take_append_drop k as)
  simp only [List.map_append, List.sum_append] at this; omega

def wf_body1 : HS :=
  seqs [ .eget fT fP, .add fP fP fONE, .eget fH fP, .add fP fP fONE,
      .eget fC fP, .add fP fP fONE,
      .aget fXT aX fT, .aget fXH aX fH, .sub fD fXT fXH, .ite fD (.add fSX fSX fC) .skip,
      .aget fXT aY fT, .aget fXH aY fH, .sub fD fXH fXT, .ite fD (.add fSY fSY fC) .skip,
      .add fK fK fONE ]

def wf_Inv1 (A : St W) (as : List IntegerArc) (X Y : Finset ℕ) (k : ℕ) (S : St W) : Prop :=
  S.a = A.a ∧ S.e = A.e ∧ S.v wN = A.v wN ∧ S.v wL = A.v wL ∧ S.v wM = A.v wM ∧
  S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (3 + 3 * k) ∧
  S.v fK = BitVec.ofNat W k - BitVec.ofNat W as.length ∧
  S.v fSX = BitVec.ofNat W (sumIn (as.take k) X) ∧ S.v fSY = BitVec.ofNat W (sumOut (as.take k) Y)

theorem wf_bit_cond (hW : 1 ≤ W) (h2 : 2 ≤ 2 ^ (W - 1)) (P Q : Prop) [Decidable P] [Decidable Q] :
    (BitVec.ofNat W (if P then 1 else 0) - BitVec.ofNat W (if Q then 1 else 0)).toInt < 0 ↔
      ¬ P ∧ Q := by
  rw [wf_sub hW (by split_ifs <;> omega) (by split_ifs <;> omega)]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem wf_step1 (hW : 1 ≤ W) (A : St W) (n : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (he : ∀ j (h : j < as.length), A.e (3 + 3 * j) = BitVec.ofNat W as[j].tail ∧
      A.e (4 + 3 * j) = BitVec.ofNat W as[j].head ∧ A.e (5 + 3 * j) = BitVec.ofNat W as[j].capacity)
    (hlt : ∀ e ∈ as, e.tail < n ∧ e.head < n)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1))
    (k : ℕ) (hk : k < as.length) (S : St W) (hS : wf_Inv1 A as X Y k S) :
    Runs O wf_body1 S 139 (wf_Inv1 A as X Y (k + 1)) := by
  obtain ⟨ha, hee, hN, hLv, hM, h1, hp, hK, hsx, hsy⟩ := hS
  obtain ⟨et, eh, ec⟩ := he k hk
  obtain ⟨ltt, lth⟩ := hlt as[k] (List.getElem_mem hk)
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwin : ∀ i, i ≤ n → Win W i := fun i hi => by unfold Win at hn ⊢; omega
  have sx_le : sumIn (as.take k) X < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumIn_le _ X).trans (wf_cap_take as k)) hcap
  have sy_le : sumOut (as.take k) Y < 2 ^ (W - 2) :=
    lt_of_le_of_lt ((wf_sumOut_le _ Y).trans (wf_cap_take as k)) hcap
  have sx1 := wf_sumIn_le (as.take (k + 1)) X
  have sy1 := wf_sumOut_le (as.take (k + 1)) Y
  have ct1 := wf_cap_take as (k + 1)
  have hcapk : as[k].capacity ≤ (as.map IntegerArc.capacity).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))
  have h2 : 2 ≤ 2 ^ (W - 1) := by omega
  have hA := cA_le aX
  have hB := cA_le aY
  have q0 : (3 + 3 * k) < 2 ^ (W - 1) := by omega
  have q1 : (3 + 3 * k + 1) < 2 ^ (W - 1) := by omega
  have q2 : (3 + 3 * k + 1 + 1) < 2 ^ (W - 1) := by omega
  have r0 := wf_toInt_ofNat hW q0
  have r1 := wf_toInt_ofNat hW q1
  have r2 := wf_toInt_ofNat hW q2
  have n0 := wf_nat hW q0
  have n1 := wf_nat hW q1
  have n2 := wf_nat hW q2
  simp only [fP, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM] at hp h1 hK hsx hsy hN hLv hM
  have eh' : A.e (3 + 3 * k + 1) = BitVec.ofNat W as[k].head := by
    rw [show 3 + 3 * k + 1 = 4 + 3 * k by ring]; exact eh
  have ec' : A.e (3 + 3 * k + 1 + 1) = BitVec.ofNat W as[k].capacity := by
    rw [show 3 + 3 * k + 1 + 1 = 5 + 3 * k by ring]; exact ec
  have rt := wf_toInt_ofNat hW (show as[k].tail < 2 ^ (W - 1) by omega)
  have rh := wf_toInt_ofNat hW (show as[k].head < 2 ^ (W - 1) by omega)
  have xt := hX _ ltt
  have xh := hX _ lth
  have yt := hY _ ltt
  have yh := hY _ lth
  simp only [aX, aY] at xt xh yt yh
  have wt := hwin _ ltt.le
  have wh := hwin _ lth.le
  refine Runs.mono (P := wf_Inv1 A as X Y (k + 1))
    (wf_cons (HExec.eget _ _ _ ?g1) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g2) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.eget _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.aget _ _ _ _ ?g4 ?g5) <| wf_cons (HExec.aget _ _ _ _ ?g6 ?g7) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.aget _ _ _ _ ?g8 ?g9) <| wf_cons (HExec.aget _ _ _ _ ?g10 ?g11) <|
      wf_cons (HExec.sub _ _ _ _) <| wf_cons_ite _ _ _ <|
      wf_cons (HExec.add _ _ _ _) <| wf_nil ?post)
    ?cost (fun _ h => h)
  case g1 => simp [fP, hp, r0]; omega
  case g2 => simp [fP, fT, fONE, hp, h1, wf_succ, r1]; omega
  case g3 => simp [fP, fT, fH, fONE, hp, h1, wf_succ, r2]; omega
  case g4 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g5 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g6 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g7 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case g8 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g9 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wt
  case g10 => simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
  case g11 => simpa [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh] using wh
  case post =>
    unfold wf_Inv1
    refine ⟨by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hN], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hLv],
      by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hM], by simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh], ?_, ?_, ?_, ?_⟩
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh]
      congr 1
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hK]
      rw [← wf_succ k]; abel
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsx, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumIn_succ _ _ _ hk]
      split_ifs <;> simp [BitVec.ofNat_add]
    · simp [fP, fT, fH, fC, fXT, fXH, fSX, fSY, fK, fONE, fD, wN, wL, wM, aX, aY, St.nat, hp, h1, hee, ha, wf_succ, n0, n1, n2, et, eh', ec', rt, rh, xt, xh, yt, yh, hsy, -BitVec.toInt_sub]
      simp only [wf_bit_cond hW h2, wf_sumOut_succ _ _ _ hk]
      split_ifs <;> simp_all [BitVec.ofNat_add]
  case cost =>
    generalize cA aX = ca at *
    generalize cA aY = cb at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def wf_bodyY : HS :=
  seqs [ .aget fXT aY fV, .sub fB fONE fXT, .eset fP fB, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_bodyX : HS :=
  seqs [ .aget fXT aX fV, .eset fP fXT, .add fP fP fONE,
    .add fV fV fONE, .add fK fK fONE ]

def wf_Inv2 (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (bit : ℕ → BitVec W)
    (n L k : ℕ) (S : St W) : Prop :=
  S.a = a0 ∧ S.v fONE = BitVec.ofNat W 1 ∧ S.v fP = BitVec.ofNat W (L + k) ∧
  S.v fV = BitVec.ofNat W k ∧ S.v fK = BitVec.ofNat W k - BitVec.ofNat W n ∧
  ∀ j, S.e j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j

theorem wf_e_step (e0 e1 : ℕ → BitVec W) (bit : ℕ → BitVec W) (L k : ℕ)
    (h : ∀ j, e1 j = if L ≤ j ∧ j < L + k then bit (j - L) else e0 j) (j : ℕ) :
    (if j = L + k then bit k else e1 j) =
      if L ≤ j ∧ j < L + (k + 1) then bit (j - L) else e0 j := by
  rw [h j]
  by_cases hj : j = L + k
  · subst hj; simp
  · rw [if_neg hj]
    by_cases h1 : L ≤ j ∧ j < L + k
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1, if_neg (by omega)]

theorem wf_stepY (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (Y : Finset ℕ) (hY : ∀ v < n, a0 aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0))
      n L k S) :
    Runs O wf_bodyY S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have yk := hY k hk
  have hB := cA_le aY
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aY] at hp h1 hK hv yk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, fB, hp, tp]) <;> omega
  case cost => generalize cA aY = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fB, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fB, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fB, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e
        (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fB, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, yk, hk, aY]
      by_cases hy : k ∈ Y <;> simp [hy]

theorem wf_stepX (hW : 1 ≤ W) (a0 : Fin NA → ℕ → BitVec W) (e0 : ℕ → BitVec W) (n L : ℕ)
    (X : Finset ℕ) (hX : ∀ v < n, a0 aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hn : Win W n) (hL : L + n + 1 < 2 ^ (W - 1)) (k : ℕ) (hk : k < n) (S : St W)
    (hS : wf_Inv2 a0 e0 (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L k S) :
    Runs O wf_bodyX S 40 (wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1)) := by
  obtain ⟨ha, h1, hp, hv, hK, hE⟩ := hS
  have hwk : Win W k := by unfold Win at hn ⊢; omega
  have tk := wf_toInt_ofNat hW (show k < 2 ^ (W - 1) by omega)
  have nk := wf_nat hW (show k < 2 ^ (W - 1) by omega)
  have tp := wf_toInt_ofNat hW (show L + k < 2 ^ (W - 1) by omega)
  have np := wf_nat hW (show L + k < 2 ^ (W - 1) by omega)
  have xk := hX k hk
  have hB := cA_le aX
  simp only [fP, fXT, fK, fONE, fD, fV, fB, aX] at hp h1 hK hv xk
  refine Runs.mono (P := wf_Inv2 a0 e0
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L (k + 1))
    (wf_cons (HExec.aget _ _ _ _ ?g1 ?g2) <|
      wf_cons (HExec.eset _ _ _ ?g3) <| wf_cons (HExec.add _ _ _ _) <|
      wf_cons (HExec.add _ _ _ _) <| wf_cons (HExec.add _ _ _ _) <| wf_nil ?post) ?cost (fun _ h => h)
  case g1 => simp [fV, hv, tk]
  case g2 => simpa [fV, St.nat, hv, nk] using hwk
  case g3 => (simp [fP, fV, fXT, hp, tp]) <;> omega
  case cost => generalize cA aX = cb at *; omega
  case post =>
    refine ⟨by simp [ha], by simp [fONE, fXT, fP, fV, fK, h1], ?_, ?_, ?_, ?_⟩
    · (simp [fONE, fXT, fP, fV, fK, h1, hp, wf_succ]) <;> congr 1
    · simp [fONE, fXT, fP, fV, fK, h1, hv, wf_succ]
    · simp [fONE, fXT, fP, fV, fK, h1, hK]; rw [← wf_succ k]; abel
    · intro j
      have := wf_e_step e0 S.e (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) L k hE j
      simp only [St.sete_e, St.setv_e] at this ⊢
      rw [← this]
      simp only [St.nat, St.setv_v, fP, fXT, fV, fONE]
      simp [hp, np, h1, hv, nk, ha, xk, aX]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wf_one_le (n : ℕ) (hn : Win W n) : 1 ≤ W := by
  by_contra h
  have : W = 0 := by omega
  subst this; unfold Win at hn; simp at hn

def wf_target (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ) (A' : St W) : Prop :=
  ∀ j : ℕ, A'.e j =
    if L ≤ j ∧ j < L + n then
      BitVec.ofNat W (if j - L ∈ (if sumIn as X ≤ sumOut as Y then X else Finset.range n \ Y)
        then 1 else 0)
    else A.e j

theorem wf_tail (A : St W) (n L : ℕ) (as : List IntegerArc) (X Y : Finset ℕ)
    (hN : A.v wN = BitVec.ofNat W n) (hLv : A.v wL = BitVec.ofNat W L)
    (hX : ∀ v < n, A.a aX v = BitVec.ofNat W (if v ∈ X then 1 else 0))
    (hY : ∀ v < n, A.a aY v = BitVec.ofNat W (if v ∈ Y then 1 else 0))
    (hn : Win W n) (hcap : (as.map IntegerArc.capacity).sum < 2 ^ (W - 2))
    (hL : L + n + 1 < 2 ^ (W - 1))
    (S1 : St W) (hS : wf_Inv1 A as X Y as.length S1) :
    Runs O (seqs [ .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
      .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) S1 (n * 45 + 30)
      (wf_target A n L as X Y) := by
  have hW := wf_one_le n hn
  obtain ⟨ha, hee, hN1, hLv1, -, h1, -, -, hsx, hsy⟩ := hS
  rw [List.take_length] at hsx hsy
  simp only [fONE, wL, wN, fSX, fSY] at h1 hLv1 hN1 hsx hsy hN hLv
  have hW2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have sxl := wf_sumIn_le as X
  have syl := wf_sumOut_le as Y
  have hc0 : cC 0 = 2 := cC_0
  set sx := sumIn as X
  set sy := sumOut as Y
  have hcmp := wf_sub hW (show sy < 2 ^ (W - 1) by omega) (show sx < 2 ^ (W - 1) by omega)
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have tn := wf_toInt_ofNat hW (show n < 2 ^ (W - 1) by omega)

  set S2 := ((((S1.setv fD (S1.v fSY - S1.v fSX)).setv fP ((S1.setv fD (S1.v fSY - S1.v fSX)).v wL)).setv
    fV (BitVec.ofInt W 0)).setv fK (BitVec.ofInt W 0)) with hS2
  set S3 := S2.setv fK (S2.v fK - S2.v wN) with hS3
  have hc : ∀ k (S : St W) (bit : ℕ → BitVec W), k ≤ n → wf_Inv2 S3.a S3.e bit n L k S →
      (S.v fK).toInt = (k : ℤ) - n := by
    intro k S bit hk h
    rw [h.2.2.2.2.1, wf_sub hW (by omega) (by omega)]
  have base : ∀ bit : ℕ → BitVec W, wf_Inv2 S3.a S3.e bit n L 0 S3 := by
    intro bit
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, h1]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wL, hLv1, hLv]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, i0]
    · simp [hS3, hS2, fONE, fK, fV, fP, fD, wN, i0, hN1, hN]
    · intro j; simp
  have hdS3 : S3.v fD = BitVec.ofNat W sy - BitVec.ofNat W sx := by
    simp [hS3, hS2, fK, fV, fP, fD, fSX, fSY, hsx, hsy]
  have haS3 : S3.a = A.a := by simp [hS3, hS2, ha]
  have heS3 : S3.e = A.e := by simp [hS3, hS2, hee]
  refine Runs.mono (P := wf_target A n L as X Y)
    (wf_cons (HExec.sub _ _ _ _) <| wf_cons (HExec.mov _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := 0) (Runs.ite (ca := n * (40 + 5) + 5) (cb := n * (40 + 5) + 5) ?bT ?bF)
        (fun _ h => wf_nil h)) ?cost (fun _ h => h)
  case cost => rw [hc0]; simp only [max_self]; omega
  case bT =>
    intro hlt
    have hlt' : (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyY n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ Finset.range n \ Y then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepY hW S3.a S3.e n L Y (by rw [haS3]; exact hY) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_neg (show ¬ sx ≤ sy by omega)]
  case bF =>
    intro hlt
    have hlt' : ¬ (S3.v fD).toInt < 0 := hlt
    rw [hdS3, hcmp] at hlt'
    refine (hloop_count' (O := O) fK wf_bodyX n 40 (wf_Inv2 S3.a S3.e
      (fun v => BitVec.ofNat W (if v ∈ X then 1 else 0)) n L)
      (fun k S hk h => hc k S _ hk h)
      (fun k hk S h => wf_stepX hW S3.a S3.e n L X (by rw [haS3]; exact hX) hn hL k hk S h)
      S3 (base _)).mono le_rfl ?_
    intro A' h j
    rw [h.2.2.2.2.2 j, heS3, if_pos (show sx ≤ sy by omega)]

theorem finishG_spec : FinishGSpec := by
  intro W O A n L as X Y hN hLv hM hLdef he hlt hX hY hn hcap hL
  have hW := wf_one_le n hn
  have hc0 : cC 0 = 2 := cC_0
  have hc1 : cC 1 = 4 := cC_1
  have hc3 : cC 3 ≤ 20 := by decide
  have i0 : BitVec.ofInt W 0 = BitVec.ofNat W 0 := wf_ofInt_nat 0
  have i1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := wf_ofInt_nat 1
  have i3 : BitVec.ofInt W 3 = BitVec.ofNat W 3 := wf_ofInt_nat 3
  have hm : as.length < 2 ^ (W - 1) := by omega
  set S0 := ((((A.setv fONE (BitVec.ofInt W 1)).setv fSX (BitVec.ofInt W 0)).setv fSY
    (BitVec.ofInt W 0)).setv fP (BitVec.ofInt W 3)).setv fK (BitVec.ofInt W 0) with hS0
  set S1 := S0.setv fK (S0.v fK - S0.v wM) with hS1
  have init : wf_Inv1 A as X Y 0 S1 := by
    refine ⟨by simp [hS1, hS0], by simp [hS1, hS0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wN]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wL]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i1]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i3]
    · have hM' : A.v 57 = BitVec.ofNat W as.length := hM
      simp [hS1, hS0, fONE, fSX, fSY, fP, fK, wM, i0, hM']
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumIn]
    · simp [hS1, hS0, fONE, fSX, fSY, fP, fK, i0, sumOut]
  have hc : ∀ k (S : St W), k ≤ as.length → wf_Inv1 A as X Y k S →
      (S.v fK).toInt = (k : ℤ) - as.length := by
    intro k S hk h
    rw [h.2.2.2.2.2.2.2.1, wf_sub hW (by omega) hm]
  have hL' : 3 + 3 * as.length + n + 1 < 2 ^ (W - 1) := by omega
  show Runs O (seqs [ .setc fONE 1, .setc fSX 0, .setc fSY 0, .setc fP 3, .setc fK 0, .sub fK fK wM,
    .loop fK wf_body1, .sub fD fSY fSX, .mov fP wL, .setc fV 0, .setc fK 0, .sub fK fK wN,
    .ite fD (.loop fK wf_bodyY) (.loop fK wf_bodyX) ]) A _ _
  refine Runs.mono
    (wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <|
      wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.setc _ _ _) <| wf_cons (HExec.sub _ _ _ _) <|
      wf_consR (c2 := n * 45 + 30)
        (hloop_count' (O := O) fK wf_body1 as.length 139 (wf_Inv1 A as X Y) hc
          (fun k hk S h => wf_step1 hW A n as X Y he hlt hX hY hn hcap hL' k hk S h) S1 init)
        (fun S h => wf_tail A n L as X Y hN hLv hX hY hn hcap hL S h)) ?cost (fun _ h => h)
  rw [hc0, hc1]; omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
namespace ChenCapacityTerminals.Exact.HV
theorem loadIn_spec_stub : LoadSpec := loadIn_spec
theorem extract_spec_stub : ExtractSpec := extract_spec
theorem finishR_spec_stub : FinishRSpec := finishR_spec
theorem finishG_spec_stub : FinishGSpec := finishG_spec
end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def runVM (P : WordProgram) : HS :=
  seqs [.setc vPC 0, .setc vRUN (-1), .setc vONE 1, .mov vQB wL, vmLoop P]

theorem HExec.seqs_cons' {s : HS} {r : List HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    {tr1 tr2 : List IntegerQuery}
    (h1 : HExec O s A t1 tr1 A1) (h2 : HExec O (seqs r) A1 t2 tr2 A2) :
    HExec O (seqs (s :: r)) A (t1 + t2) (tr1 ++ tr2) A2 := HExec.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem I1_arrs_ge : ∀ t ∈ I1.arrs, 8 ≤ t.val := by decide

theorem isum_le_mul (N : ℕ) : isum N ≤ N * (Nat.size N + 1) := isum_le_stub N

theorem cIns_isum_le (N : ℕ) : cIns * isum N ≤ N * (4000 * (Nat.size N + 1)) := by
  have := Nat.mul_le_mul_left cIns (isum_le_mul N)
  simp only [cIns] at *; nlinarith

theorem wpass (hW : 1 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (rev : Bool) (arr : Fin NA) (harr : 16 ≤ arr.val)
    (A : St W) (m n : ℕ) (ws' : List ℤ) (time : ℕ) (trace : List IntegerQuery)
    (out : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hM : A.v wM = BitVec.ofNat W m) (hN : A.v wN = BitVec.ofNat W n)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * m))
    (hz : ∀ j, 3 + 3 * m ≤ j → A.e j = 0)
    (hmap : ∀ a, loadWords W ws' a = VMem W (LoadMap rev A (3 + 3 * m)) (fun _ => 0) a)
    (hrun : WordRun P O 0 (loadWords W ws') time trace out)
    (hB : VBound W (3 + 3 * m + n + time) (3 + 3 * m)) :
    ∃ t A', HExec O (seqs [loadIn rev, runVM P, extract arr]) A t trace A' ∧
      (∀ v < n, A'.a arr v = out ((3 + 3 * m + v : ℕ) : ℤ)) ∧ A'.e = A.e ∧
      (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
      (∀ t : Fin NA, 16 ≤ t.val → t ≠ arr → A'.a t = A.a t) ∧
      (∃ M0 M1 N0 N1, N0 + N1 ≤ 3 + 3 * m + n + time ∧ DInv I0 A' M0 N0 ∧ DInv I1 A' M1 N1) ∧
      t ≤ (2 * (3 + 3 * m + n + time) + 2) *
        ((KP P + 100000) * (Nat.size (3 + 3 * m + n + time) + 2) ^ 2) := by
  set L := 3 + 3 * m with hLdef
  set Nmax := L + n + time with hNmax
  have hwin : Win W (8 * Nmax + 8) := hB.1
  have hbig : 32 * (8 * Nmax + 8) + 132 ≤ 2 ^ (W - 1) := by
    have h : 100 + 32 * (8 * Nmax + 8) + 32 ≤ 2 ^ (W - 1) := hwin
    linarith
  obtain ⟨N, hNL, t1, A1, E1, ⟨d0, wf⟩, ht1⟩ :=
    loadIn_spec_stub W O rev A m h0 hM (win_mono (by omega) hwin)
  have d1 : DInv I1 A1 (fun _ => 0) 0 :=
    vm_dinv_congr h1 wf.2.1 (fun t ht => wf.2.2.1 t (I1_arrs_ge t ht))
  have hL1 : A1.v wL = BitVec.ofNat W L := by rw [wf.1 wL (by decide), hL]
  have hN1 : A1.v wN = BitVec.ofNat W n := by rw [wf.1 wN (by decide), hN]
  set B3 := ((A1.setv vPC (BitVec.ofInt W 0)).setv vRUN (BitVec.ofInt W (-1))).setv vONE
    (BitVec.ofInt W 1) with hB3
  set A2 := B3.setv vQB (B3.v wL) with hA2
  have hq2 : A2.v vQB = BitVec.ofNat W L := by simp [hA2, hB3, hL1, show wL ≠ vONE by decide, show wL ≠ vRUN by decide,
    show wL ≠ vPC by decide]
  have hLt : L < 2 ^ (W - 1) := by omega
  have hv2 : VRel A2 (loadWords W ws') 0 N 0 := by
    refine ⟨LoadMap rev A L, fun _ => 0,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d0 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _)
        _ (by decide) _) _ (by decide) _, hmap, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hA2, hB3, show vPC ≠ vQB by decide, show vPC ≠ vONE by decide, show vPC ≠ vRUN by decide]
    · simp [hA2, hB3, show vRUN ≠ vQB by decide, show vRUN ≠ vONE by decide]
    · simp [hA2, hB3, show vONE ≠ vQB by decide]
    · rw [hq2, toInt_ofNat_small hW hLt]; omega
    · intro j hj
      rw [hq2, toInt_ofNat_small hW hLt] at hj
      simp only [hA2, hB3, St.setv_e]; rw [wf.2.2.2]; exact hz j (by omega)
  obtain ⟨t3, A3, N0', N1', E3, hout, hf3, hN0, hN1', hNs, ht3⟩ :=
    vm_run (O := O) hW P hP hlen Nmax L hB 0 _ time trace out hrun A2 N 0 hv2
      (by rw [hq2, toInt_ofNat_small hW hLt]; simp) (by omega)
  obtain ⟨M0', M1', g0, g1, gm, -, -, -⟩ := hout
  have hN3 : A3.v wN = BitVec.ofNat W n := by
    rw [hf3.1 wN (by decide)]; simp [hA2, hB3, hN1, show wN ≠ vQB by decide, show wN ≠ vONE by decide,
      show wN ≠ vRUN by decide, show wN ≠ vPC by decide]
  have hL3 : A3.v wL = BitVec.ofNat W L := by
    rw [hf3.1 wL (by decide)]; simp [hA2, hB3, hL1, show wL ≠ vQB by decide, show wL ≠ vONE by decide,
      show wL ≠ vRUN by decide, show wL ≠ vPC by decide]
  obtain ⟨t4, A4, E4, ⟨k0, ka, xf⟩, ht4⟩ :=
    extract_spec_stub W O arr harr A3 M0' N0' n L g0 hN3 hL3 (win_mono (by omega) hwin)
      (win_mono (by omega) hwin) (by omega)
  have ER : HExec O (runVM P) A1 (cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) trace A3 :=
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.setc _ _ _)
      (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (HExec.mov _ _ _)
        (HExec.seqs_cons' E3 (HExec.seqs_nil _)))))).cast rfl (by simp)
  refine ⟨t1 + ((cC 0 + (cC (-1) + (cC 1 + (2 + (t3 + 0))))) + (t4 + 0)), A4,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' ER (HExec.seqs_cons' E4
      (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvL : L + v < 2 ^ (W - 1) := by linarith
    rw [ka v hv, gm, vmem_inR _ _ _ ⟨by
      have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
      push_cast; omega, by exact_mod_cast hvL⟩]
    congr 1
  · rw [xf.2.2.2, hf3.2.2.1]; simp only [hA2, hB3, St.setv_e]; exact wf.2.2.2
  · intro x hx
    have n1 : x ≠ vQB := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ vONE := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ vPC := fun e => by rw [e] at hx; revert hx; decide
    rw [xf.1 x (by omega), hf3.1 x hx]
    simp only [hA2, hB3, St.setv_v, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
    exact wf.1 x (by omega)
  · intro t ht hta
    rw [xf.2.2.1 t (by omega) hta, hf3.2.1 t ht]
    simp only [hA2, hB3, St.setv_a]; exact wf.2.2.1 t (by omega)
  · exact ⟨M0', M1', N0', N1', hNs, k0, vm_dinv_congr g1 xf.2.1 (fun t ht =>
      xf.2.2.1 t (I1_arrs_ge t ht) (fun e => by have := I1_arrs_lt t ht; rw [e] at this; omega))⟩
  · set S := (Nat.size Nmax + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQdef
    have hQ : Q = KP P * S + 100000 * S := by rw [hQdef]; ring
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hsz : ∀ k, k ≤ Nmax → Nat.size k + 1 ≤ S ∧ (Nat.size k + 1) ^ 2 ≤ S := by
      intro k hk
      have h1 := Nat.size_le_size hk
      have h2 : (Nat.size k + 1) ^ 2 ≤ S := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, h2⟩
      have : Nat.size k + 1 ≤ (Nat.size k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have hKS : KP P ≤ KP P * S := Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨aL1, aL2⟩ := hsz L (by omega)
    obtain ⟨aN1, -⟩ := hsz N (by omega)
    obtain ⟨b1, b2⟩ := hsz N0' (by omega)
    obtain ⟨c1, -⟩ := hsz N1' (by omega)
    have p1 : L * (cGet * (Nat.size L + 1) ^ 2 + 100) + cIns * isum N ≤ L * Q := by
      have a := cIns_isum_le N
      have b : N * (4000 * (Nat.size N + 1)) ≤ L * (4000 * S) := Nat.mul_le_mul hNL (by omega)
      have c : cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S ≤ Q := by
        rw [hQ]; simp only [cGet]; generalize KP P * S = KS at *
        generalize (Nat.size L + 1) ^ 2 = X at *; omega
      have := Nat.mul_le_mul_left L c
      have e : L * (cGet * (Nat.size L + 1) ^ 2 + 100 + 4000 * S) =
          L * (cGet * (Nat.size L + 1) ^ 2 + 100) + L * (4000 * S) := by ring
      omega
    have p3 : time * (KP P + cFlow * S) ≤ time * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; unfold cFlow; simp only [cGet]
      generalize KP P * S = KS at *; omega
    have p4 : cIns * (isum N0' + isum N1') ≤ Nmax * Q := by
      have a := cIns_isum_le N0'
      have a' := cIns_isum_le N1'
      have b : N0' * (4000 * (Nat.size N0' + 1)) ≤ N0' * (4000 * S) := Nat.mul_le_mul_left _ (by omega)
      have b' : N1' * (4000 * (Nat.size N1' + 1)) ≤ N1' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have c : (N0' + N1') * (4000 * S) ≤ Nmax * Q :=
        Nat.mul_le_mul (by omega) (by rw [hQ]; generalize KP P * S = KS at *; omega)
      rw [Nat.add_mul] at c; rw [Nat.mul_add]; omega
    have p5 : n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) ≤ n * Q := by
      apply Nat.mul_le_mul_left; rw [hQ]; simp only [cGet]
      generalize KP P * S = KS at *; generalize (Nat.size N0' + 1) ^ 2 = X at *; omega
    have p6 : cC 0 + (cC (-1) + (cC 1 + 2)) = 14 := by decide
    have hQb : 100000 ≤ Q := by rw [hQ]; generalize KP P * S = KS at *; omega
    have hsum : (2 * Nmax + 2) * Q = L * Q + n * Q + time * Q + Nmax * Q + Q + Q := by
      rw [hNmax]; ring
    rw [hsum]
    have ht3' : t3 ≤ time * (KP P + cFlow * S) + cIns * (isum N0' + isum N1') := by omega
    generalize L * Q = LQ at *
    generalize n * Q = nQ at *
    generalize time * Q = tQ at *
    generalize Nmax * Q = NQ at *
    generalize time * (KP P + cFlow * S) = T3 at *
    generalize cIns * (isum N0' + isum N1') = I3 at *
    generalize L * (cGet * (Nat.size L + 1) ^ 2 + 100) = T1 at *
    generalize cIns * isum N = I1 at *
    generalize n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) = T4 at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def arcField (e : IntegerArc) (o : ℕ) : ℕ :=
  if o = 0 then e.tail else if o = 1 then e.head else e.capacity

theorem arcWords_length (as : List IntegerArc) : (arcWords as).length = 3 * as.length := by
  induction as with
  | nil => simp [arcWords]
  | cons a as ih =>
    simp only [arcWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

theorem arcWords_cons (a : IntegerArc) (as : List IntegerArc) :
    arcWords (a :: as) = [(a.tail : ℤ), (a.head : ℤ), (a.capacity : ℤ)] ++ arcWords as := by
  simp [arcWords]

theorem arcWords_getD (as : List IntegerArc) (j o : ℕ) (hj : j < as.length) (ho : o < 3) :
    (arcWords as).getD (3 * j + o) 0 = (arcField as[j] o : ℤ) := by
  induction as generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    rw [arcWords_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
      interval_cases o <;> simp [arcField]
    | succ j =>
      have hj' : j < as.length := by simp at hj; omega
      rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_cons_succ]
      rw [show 3 * (j + 1) + o - (0 + 1 + 1 + 1) = 3 * j + o by omega]
      exact ih j hj'

theorem inputWords_length (G : IntegerInput) (mode : Option ℕ) :
    (inputWords G mode).length = 3 + 3 * G.arcs.length := by
  simp [inputWords, arcWords_length]; ring

def modeWord (mode : Option ℕ) : ℕ := match mode with | none => 0 | some r => r + 1

theorem inputWords_getD_lt3 (G : IntegerInput) (mode : Option ℕ) (i : ℕ) (hi : i < 3) :
    (inputWords G mode).getD i 0 =
      if i = 0 then (G.n : ℤ) else if i = 1 then (G.arcs.length : ℤ) else (modeWord mode : ℤ) := by
  unfold inputWords
  interval_cases i <;> cases mode <;> simp [modeWord]

theorem inputWords_getD_arc (G : IntegerInput) (mode : Option ℕ) (j o : ℕ)
    (hj : j < G.arcs.length) (ho : o < 3) :
    (inputWords G mode).getD (3 + 3 * j + o) 0 = (arcField G.arcs[j] o : ℤ) := by
  unfold inputWords
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + 3 * j + o - (0 + 1 + 1 + 1) = 3 * j + o by omega]
  exact arcWords_getD _ _ _ hj ho

theorem inputWords_getD_ge (G : IntegerInput) (mode : Option ℕ) (i : ℕ)
    (hi : 3 + 3 * G.arcs.length ≤ i) : (inputWords G mode).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [inputWords_length]; omega)]
  rfl

theorem idx_decomp (i m : ℕ) (h3 : 3 ≤ i) (hi : i < 3 + 3 * m) :
    (i - 3) / 3 < m ∧ (i - 3) % 3 < 3 ∧ i = 3 + 3 * ((i - 3) / 3) + (i - 3) % 3 := by
  refine ⟨by omega, Nat.mod_lt _ (by norm_num), by omega⟩

theorem hmap_of (hW : 1 ≤ W) (rev : Bool) (A : St W) (L : ℕ) (ws : List ℤ)
    (hlen : ws.length = L) (hL : L < 2 ^ (W - 1))
    (hws : ∀ i < L, loadWord rev A i = BitVec.ofInt W (ws.getD i 0)) :
    ∀ a, loadWords W ws a = VMem W (LoadMap rev A L) (fun _ => 0) a := by
  intro a
  have hbeyond : ∀ i : ℕ, L ≤ i → ws.getD i 0 = 0 := by
    intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  unfold loadWords VMem LoadMap
  by_cases hr : -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)
  · rw [if_pos hr, toInt_ofInt_inR hW hr]
    by_cases ha : a < 0
    · rw [if_pos ha, if_neg (by omega)]
    · rw [if_neg ha]
      by_cases haL : a < L
      · rw [if_pos ⟨by omega, haL⟩, hws _ (by omega)]
      · rw [if_neg (by omega), hbeyond _ (by omega)]; simp
  · rw [if_neg hr]
    have h2 : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    have hL' : (L : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hL
    by_cases ha : a < 0
    · rw [if_pos ha]; split_ifs <;> rfl
    · rw [if_neg ha, hbeyond _ (by omega)]; split_ifs <;> simp

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def header : HS :=
  seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2, .eget fT fP,
    .setc fC 3, .mul fH fC wM, .add wL fH fC, dreset I0, dreset I1, .setc fONE 1,
    .sub fD fT fONE ]

def pass (rev : Bool) (arr : Fin NA) (P : WordProgram) : HS :=
  seqs [loadIn rev, runVM P, extract arr]

def globalB (P : WordProgram) : HS :=
  seqs [ .setc wMODE 1, pass false aX P, dreset I0, dreset I1, pass true aY P, finishG ]

def rootedB (P : WordProgram) : HS :=
  seqs [ .mov wMODE fT, pass false aX P, finishR ]

def wrap (P : WordProgram) : HS :=
  seqs [ header, .ite fD (globalB P) (rootedB P) ]

def initSt (W : ℕ) (ws : List ℤ) : St W :=
  ⟨fun _ => 0, fun _ _ => 0, fun j => BitVec.ofInt W (ws.getD j 0)⟩

theorem initSt_rep (ws : List ℤ) : Rep (loadWords W ws) (initSt W ws) := by
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [loadWords, initSt]; rw [if_pos (by unfold vaddr; omega)]
  · simp only [loadWords, initSt]; rw [if_pos (by unfold aaddr; omega)]
  · simp only [loadWords, initSt]; rw [if_neg (by omega)]; simp

theorem toInt_nat_small (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofInt W (k : ℤ)).toInt = k := by
  rw [BitVec.ofInt_natCast]; exact toInt_ofNat_small hW hk

theorem dreset_used (I : DI) (hI : I.Good) {A : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hw : Win W (Nat.size N + 4)) :
    Runs O (dreset I) A (cRes * (Nat.size N + 1))
      (fun A' => DInv I A' (fun _ => 0) 0 ∧ DFrame I A A') := by
  obtain ⟨L, hL⟩ := h
  refine dreset_spec_stub W O I hI A (Nat.size N) hL.1 (fun i hi => ?_) hw
  rw [hL.2.1 i, if_neg]; simp only [Bool.not_eq_true]
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hi)

theorem dreset_fresh (I : DI) (hI : I.Good) {A : St W} (hk : A.v I.kv = 0)
    (ho : ∀ i, A.a I.oc i = 0) (hw : Win W 4) :
    Runs O (dreset I) A (cRes * 1)
      (fun A' => DInv I A' (fun _ => 0) 0 ∧ DFrame I A A') := by
  refine dreset_spec_stub W O I hI A 0 (by rw [hk]; simp) (fun i _ => ho i) (by simpa using hw)

theorem whdr (hW : 3 ≤ W) (ws : List ℤ) (n m c : ℕ) (h0 : ws.getD 0 0 = n)
    (h1 : ws.getD 1 0 = m) (h2 : ws.getD 2 0 = c) (hn : n < 2 ^ (W - 1))
    (hm : 3 + 3 * m < 2 ^ (W - 1)) (hc : c < 2 ^ (W - 1)) (hw4 : Win W 4) :
    ∃ t A1, HExec O header (initSt W ws) t [] A1 ∧ DInv I0 A1 (fun _ => 0) 0 ∧
      DInv I1 A1 (fun _ => 0) 0 ∧ A1.v wN = BitVec.ofNat W n ∧ A1.v wM = BitVec.ofNat W m ∧
      A1.v wL = BitVec.ofNat W (3 + 3 * m) ∧ A1.v fT = BitVec.ofNat W c ∧
      ((A1.v fD).toInt < 0 ↔ c = 0) ∧ A1.e = (initSt W ws).e ∧
      (∀ t : Fin NA, 16 ≤ t.val → A1.a t = (initSt W ws).a t) ∧ t ≤ 1000 := by
  have hW1 : 1 ≤ W := by omega
  have hp : 4 ≤ 2 ^ (W - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t0 : (BitVec.ofInt W ((0 : ℕ) : ℤ)).toInt = 0 := toInt_nat_small hW1 (by omega)
  have t1 : (BitVec.ofInt W ((1 : ℕ) : ℤ)).toInt = 1 := toInt_nat_small hW1 (by omega)
  have t2 : (BitVec.ofInt W ((2 : ℕ) : ℤ)).toInt = 2 := toInt_nat_small hW1 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at t0 t1 t2
  have t1' : (BitVec.ofNat W 1).toInt = 1 := by
    have := toInt_ofNat_small hW1 (show 1 < 2 ^ (W - 1) by omega); simpa using this
  have t2' : (BitVec.ofNat W 2).toInt = 2 := by
    have := toInt_ofNat_small hW1 (show 2 < 2 ^ (W - 1) by omega); simpa using this
  rw [List.getD_eq_getElem?_getD] at h0 h1 h2
  set A0 := initSt W ws with hA0
  set B1 := A0.setv fP (BitVec.ofInt W 0)
  set B2 := B1.setv wN (B1.e (B1.nat fP))
  set B3 := B2.setv fP (BitVec.ofInt W 1)
  set B4 := B3.setv wM (B3.e (B3.nat fP))
  set B5 := B4.setv fP (BitVec.ofInt W 2)
  set B6 := B5.setv fT (B5.e (B5.nat fP))
  set B7 := B6.setv fC (BitVec.ofInt W 3)
  set B8 := B7.setv fH (B7.v fC * B7.v wM)
  set B9 := B8.setv wL (B8.v fH + B8.v fC)
  have v2 : B2.v wN = BitVec.ofNat W n := by
    simp [B2, B1, St.nat, hA0, initSt, t0, h0, fP, wN, List.getD_eq_getElem?_getD]
  have v4 : B4.v wM = BitVec.ofNat W m := by
    simp [B4, B3, B2, B1, St.nat, hA0, initSt, t1, t1', h1, fP, wM, wN, List.getD_eq_getElem?_getD]
  have v6 : B6.v fT = BitVec.ofNat W c := by
    simp [B6, B5, B4, B3, B2, B1, St.nat, hA0, initSt, t2, t2', h2, fP, wM, wN, fT,
      List.getD_eq_getElem?_getD]
  have v9 : B9.v wL = BitVec.ofNat W (3 + 3 * m) := by
    have c7 : B7.v fC = BitVec.ofInt W 3 := by simp [B7]
    have m7 : B7.v wM = BitVec.ofNat W m := by rw [← v4]; simp [B7, B6, B5, fC, wM, fT, fP]
    have h8 : B8.v fH = B7.v fC * B7.v wM := by simp [B8]
    have c8 : B8.v fC = B7.v fC := by simp [B8, fH, fC]
    have this : B8.v fH + B8.v fC = BitVec.ofInt W 3 * BitVec.ofNat W m + BitVec.ofInt W 3 := by
      rw [h8, c8, c7, m7]
    have e9 : B9.v wL = B8.v fH + B8.v fC := by simp [B9]
    rw [e9, this, show BitVec.ofInt W 3 = BitVec.ofNat W 3 by simp, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add]
    congr 1; ring
  have E9 : HExec O (seqs [ .setc fP 0, .eget wN fP, .setc fP 1, .eget wM fP, .setc fP 2,
      .eget fT fP, .setc fC 3, .mul fH fC wM, .add wL fH fC]) A0
      (cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0))))))))) [] B9 :=
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))))
  have k9 : ∀ x : Fin NV, x.val < 32 → B9.v x = 0 := by
    intro x hx
    have n1 : x ≠ fP := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ wN := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ wM := fun e => by rw [e] at hx; revert hx; decide
    have n4 : x ≠ fT := fun e => by rw [e] at hx; revert hx; decide
    have n5 : x ≠ fC := fun e => by rw [e] at hx; revert hx; decide
    have n6 : x ≠ fH := fun e => by rw [e] at hx; revert hx; decide
    have n7 : x ≠ wL := fun e => by rw [e] at hx; revert hx; decide
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt, St.setv_v, n1, n2, n3, n4, n5, n6, n7]
  have a9 : ∀ t : Fin NA, ∀ i, B9.a t i = 0 := by
    intro t i; simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0, initSt]
  obtain ⟨t10, B10, E10, ⟨d0, df0⟩, ht10⟩ :=
    dreset_fresh (O := O) I0 I0_good (k9 _ (by decide)) (fun i => a9 _ i) hw4
  obtain ⟨t11, B11, E11, ⟨d1, df1⟩, ht11⟩ :=
    dreset_fresh (O := O) I1 I1_good (by rw [df0.1 _ (by decide) (by decide)]; exact k9 _ (by decide))
      (fun i => by rw [df0.2.1 _ (by decide)]; exact a9 _ i) hw4
  have d0' := vm_dinv_other10 d0 df1
  have hdec : (4 : ℕ) ≤ 4 := le_rfl
  set B12 := B11.setv fONE (BitVec.ofInt W 1)
  set B13 := B12.setv fD (B12.v fT - B12.v fONE)
  have keep : ∀ x : Fin NV, 32 ≤ x.val → x ≠ fONE → x ≠ fD → B13.v x = B9.v x := by
    intro x hx h1 h2
    simp only [B13, B12, St.setv_v, if_neg h1, if_neg h2]
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide)]
  have vT : B13.v fT = BitVec.ofNat W c := by
    rw [keep fT (by decide) (by decide) (by decide), ← v6]; simp [B9, B8, B7, fT, fC, fH, wL]
  have vONE' : B12.v fONE = 1 := by simp [B12]
  have vT12 : B12.v fT = BitVec.ofNat W c := by
    rw [← vT]; simp [B13, B12, fD, fT]
  refine ⟨_, B13, HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B1, t0]))
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B3, t1, t1']))
        (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ (by simp [B5, t2, t2']))
          (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.mul _ _ _ _)
            (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons E10 (HExec.seqs_cons E11
              (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.sub _ _ _ _)
                (HExec.seqs_nil _))))))))))))),
    vm_dinv_setv (vm_dinv_setv d0' _ (by decide) _) _ (by decide) _,
    vm_dinv_setv (vm_dinv_setv d1 _ (by decide) _) _ (by decide) _, ?_, ?_, ?_, vT, ?_, ?_, ?_, ?_⟩
  · rw [keep wN (by decide) (by decide) (by decide), ← v2]; simp [B9, B8, B7, B6, B5, B4, B3, wN, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wM (by decide) (by decide) (by decide), ← v4]; simp [B9, B8, B7, B6, B5, wM,
      fT, fC, fH, wL, fP]
  · rw [keep wL (by decide) (by decide) (by decide), v9]
  · have e13 : B13.v fD = BitVec.ofNat W c - 1 := by
      simp only [B13, St.setv_v, if_pos rfl, if_true]; rw [vT12, vONE']
    rw [e13]
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0; rw [toInt_m1 hW1]; simp
    · have : BitVec.ofNat W c - 1 = BitVec.ofNat W (c - 1) := by
        have e1 : BitVec.ofNat W c = BitVec.ofNat W (c - 1) + 1 := by
          rw [pc_succ, Nat.sub_add_cancel hc0]
        rw [e1, add_sub_cancel_right]
      rw [this, toInt_ofNat_small hW1 (by omega)]; omega
  · simp only [B13, B12, St.setv_e]; rw [df1.2.2.1, df0.2.2.1]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1]
  · intro t ht
    simp only [B13, B12, St.setv_a]
    rw [df1.2.1 t (fun hm => by have := I1_arrs_lt t hm; omega),
      df0.2.1 t (fun hm => by have := I0_arrs_lt t hm; omega)]
    simp [B9, B8, B7, B6, B5, B4, B3, B2, B1, hA0]
  · have : cC 0 + (1 + (cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (1 + 0)))))))) ≤ 100 := by decide
    have : cC 1 ≤ 4 := by decide
    simp only [cRes] at ht10 ht11
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact

theorem rev_cut_complement (G : Network) (hG : G.Valid) (Y : Finset ℕ) :
    cut (reverseNetwork G) Y = cut G (G.vertices \ Y) := by
  unfold cut weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have h := hG e he
  simp only [Function.comp_apply, Finset.mem_sdiff]
  by_cases h1 : e.head ∈ Y <;> by_cases h2 : e.tail ∈ Y <;> simp [h1, h2, h.1, h.2.1]

def IntegerInput.reverse (G : IntegerInput) : IntegerInput :=
  ⟨G.n, G.arcs.map fun e => ⟨e.head, e.tail, e.capacity⟩⟩

theorem IntegerInput.reverse_network (G : IntegerInput) :
    G.reverse.network = reverseNetwork G.network := by
  simp [IntegerInput.reverse, IntegerInput.network, reverseNetwork, List.map_map, Function.comp_def]

theorem weight_reverse_single (G : Network) (a b : ℕ) :
    weight (reverseNetwork G) {a} {b} = weight G {b} {a} := by
  unfold weight reverseNetwork
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, Finset.mem_singleton]
  by_cases h1 : e.head = a <;> by_cases h2 : e.tail = b <;> simp [h1, h2]

theorem coalesce_length_eq_card (G : Network) (r : ℕ) :
    (coalesce G r).arcs.length = ((G.vertices ×ˢ G.vertices).filter fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight G {p.1} {p.2}).card := by
  classical
  unfold coalesce
  simp only [List.length_map]
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList, Multiset.filter_coe, Multiset.coe_card]
  rfl

theorem reverseNetwork_vertices (G : Network) : (reverseNetwork G).vertices = G.vertices := rfl

theorem supportSize_reverse (G : IntegerInput) :
    supportSize G.reverse = supportSize G := by
  classical
  unfold supportSize
  rw [IntegerInput.reverse_network, coalesce_length_eq_card, coalesce_length_eq_card,
    reverseNetwork_vertices]
  have hn : G.reverse.n = G.n := rfl
  rw [hn]
  congr 1
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hp
    rw [weight_reverse_single] at h5
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, h5⟩
    simp [IntegerInput.network] at h1; omega
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hq
    refine ⟨⟨h2, h1⟩, Ne.symm h3, ?_, by rw [weight_reverse_single]; exact h5⟩
    simp [IntegerInput.network] at h1; omega

end ChenCapacityTerminals.Exact

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem inputWords_getD_ne2 (G : IntegerInput) (mode mode' : Option ℕ) (i : ℕ) (hi : i ≠ 2) :
    (inputWords G mode).getD i 0 = (inputWords G mode').getD i 0 := by
  by_cases h3 : i < 3
  · interval_cases i <;> simp_all [inputWords]
  · unfold inputWords
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
      List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp

theorem hws_fwd (A : St W) (G : IntegerInput) (mode mode' : Option ℕ)
    (hmode : A.v wMODE = BitVec.ofInt W (modeWord mode' : ℤ))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G mode).getD j 0)) :
    ∀ i < 3 + 3 * G.arcs.length,
      loadWord false A i = BitVec.ofInt W ((inputWords G mode').getD i 0) := by
  intro i _
  unfold loadWord
  by_cases h2 : i = 2
  · subst h2; rw [if_pos rfl, hmode, inputWords_getD_lt3 _ _ _ (by norm_num)]; simp
  · rw [if_neg h2, show srcIdx false i = i by simp [srcIdx], he, inputWords_getD_ne2 _ _ _ _ h2]

theorem hws_rev (A : St W) (G : IntegerInput)
    (hmode : A.v wMODE = BitVec.ofInt W 1)
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G none).getD j 0)) :
    ∀ i < 3 + 3 * G.arcs.length,
      loadWord true A i = BitVec.ofInt W ((inputWords G.reverse (some 0)).getD i 0) := by
  intro i hi
  unfold loadWord
  by_cases h2 : i = 2
  · subst h2; rw [if_pos rfl, hmode, inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord]
  rw [if_neg h2]
  by_cases h3 : i < 3
  · rw [show srcIdx true i = i by unfold srcIdx; rw [if_neg (by omega), if_neg (by omega)], he]
    interval_cases i
    · simp [inputWords, IntegerInput.reverse]
    · simp [inputWords, IntegerInput.reverse]
    · omega
  · obtain ⟨hj, ho, hi'⟩ := idx_decomp i _ (by omega) hi
    set j := (i - 3) / 3
    set o := (i - 3) % 3
    have hjr : j < G.reverse.arcs.length := by simp [IntegerInput.reverse]; exact hj
    rw [hi', he]
    have hget : G.reverse.arcs[j] = ⟨G.arcs[j].head, G.arcs[j].tail, G.arcs[j].capacity⟩ := by
      simp [IntegerInput.reverse]
    interval_cases o
    · rw [show srcIdx true (3 + 3 * j + 0) = 3 + 3 * j + 1 by
          unfold srcIdx; rw [if_pos ⟨rfl, by omega, by omega⟩],
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]
    · rw [show srcIdx true (3 + 3 * j + 1) = 3 + 3 * j + 0 by
          unfold srcIdx; rw [if_neg (by omega), if_pos ⟨rfl, by omega, by omega⟩]; omega,
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]
    · rw [show srcIdx true (3 + 3 * j + 2) = 3 + 3 * j + 2 by
          unfold srcIdx; rw [if_neg (by omega), if_neg (by omega)],
        inputWords_getD_arc _ _ _ _ hj (by norm_num), inputWords_getD_arc _ _ _ _ hjr (by norm_num),
        hget]
      simp [arcField]

theorem bit_word (out : ℤ → BitVec W) (L n v : ℕ) (hv : v < n) (h : (out ((L + v : ℕ) : ℤ)).toNat ≤ 1) :
    out ((L + v : ℕ) : ℤ) = BitVec.ofNat W (if v ∈ wordShore out L n then 1 else 0) := by
  unfold wordShore
  simp only [Finset.mem_filter, Finset.mem_range, hv, true_and]
  apply BitVec.eq_of_toNat_eq
  split_ifs with h1
  · rw [h1]; simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ W ∨ W = 0 := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · right; exact h0
      · left; exact Nat.one_lt_two_pow (by omega)
    rcases this with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · subst h3; have := (out ((L + v : ℕ) : ℤ)).isLt; simp at this; omega
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pow_W3 (hW : 3 ≤ W) : 2 ^ (W - 1) = 4 * 2 ^ (W - 3) ∧ 2 ^ (W - 2) = 2 * 2 ^ (W - 3) := by
  constructor
  · rw [show W - 1 = (W - 3) + 2 by omega, pow_add]; ring
  · rw [show W - 2 = (W - 3) + 1 by omega, pow_add]; ring

theorem vbound_of (hW : 3 ≤ W) {N L : ℕ} (hL : L ≤ N) (h : 300 * (N + 1) ≤ 2 ^ (W - 3)) :
    VBound W N L := by
  obtain ⟨h1, -⟩ := pow_W3 hW
  refine ⟨?_, ?_⟩
  · unfold Win; rw [h1]; linarith
  · linarith

theorem win_of (hW : 3 ≤ W) {k N : ℕ} (hk : k ≤ 8 * N + 8) (h : 300 * (N + 1) ≤ 2 ^ (W - 3)) :
    Win W k := by
  obtain ⟨h1, -⟩ := pow_W3 hW
  unfold Win; rw [h1]; linarith

theorem wglobal (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid) (A : St W)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G none).getD j 0))
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (globalB P) A t (tr1 ++ tr2) A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time1 + time2 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by
    have := Nat.zero_le (G.arcs.map IntegerArc.capacity).sum; linarith
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith

  set A1 := A.setv wMODE (BitVec.ofInt W 1) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by simp [hA1, he]
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, ⟨M0, M1, N0, N1, hNs, d0, d1⟩, ht2⟩ :=
    wpass (O := O) hW1 P hP hlen false aX (by decide) A1 m n (inputWords G (some 0)) time1 tr1 out1
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G none (some 0) (by simp [hA1, modeWord]) he1))
      hr1 (vbound_of hW (by omega) (by linarith))

  have hsz : ∀ k, k ≤ Ntot → Win W (Nat.size k + 4) := by
    intro k hk
    have := Nat.size_le_size hk
    have : Nat.size Ntot ≤ Ntot := Nat.size_le.2 Nat.lt_two_pow_self
    exact win_of hW (N := Ntot) (by omega) hsm
  obtain ⟨t3, A3, E3, ⟨e0, df0⟩, ht3⟩ := dreset_used (O := O) I0 I0_good d0 (hsz N0 (by omega))
  have d1' := vm_dinv_other01 d1 df0
  obtain ⟨t4, A4, E4, ⟨e1, df1⟩, ht4⟩ := dreset_used (O := O) I1 I1_good d1' (hsz N1 (by omega))
  have e0' := vm_dinv_other10 e0 df1
  have kv4 : ∀ x : Fin NV, 56 ≤ x.val → A4.v x = A1.v x := by
    intro x hx
    rw [df1.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
      df0.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide), hv2 x hx]
  have ke4 : A4.e = A1.e := by rw [df1.2.2.1, df0.2.2.1, he2]
  have ka4 : A4.a aX = A2.a aX := by rw [df1.2.1 aX (by decide), df0.2.1 aX (by decide)]

  have he4 : ∀ j, A4.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [ke4]; exact he1
  obtain ⟨t5, A5, E5, haY, he5, hv5, ha5, -, ht5⟩ :=
    wpass (O := O) hW1 P hP hlen true aY (by decide) A4 m n (inputWords G.reverse (some 0)) time2
      tr2 out2 e0' e1 (by rw [kv4 _ (by decide), hM1]) (by rw [kv4 _ (by decide), hN1])
      (by rw [kv4 _ (by decide), hL1])
      (fun j hj => by rw [he4, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 true A4 L _ (by rw [inputWords_length]; simp [IntegerInput.reverse, hLd, hm]) hLt
        (hws_rev A4 G (by rw [kv4 _ (by decide)]; simp [hA1]) he4))
      hr2 (vbound_of hW (by omega) (by linarith))

  have he5' : ∀ j, A5.e j = BitVec.ofInt W ((inputWords G none).getD j 0) := by rw [he5]; exact he4
  have hN5 : A5.v wN = BitVec.ofNat W n := by rw [hv5 _ (by decide), kv4 _ (by decide), hN1]
  have hL5 : A5.v wL = BitVec.ofNat W L := by rw [hv5 _ (by decide), kv4 _ (by decide), hL1]
  have hM5 : A5.v wM = BitVec.ofNat W m := by rw [hv5 _ (by decide), kv4 _ (by decide), hM1]
  have harc : ∀ j (h : j < G.arcs.length), A5.e (3 + 3 * j) = BitVec.ofNat W G.arcs[j].tail ∧
      A5.e (4 + 3 * j) = BitVec.ofNat W G.arcs[j].head ∧
      A5.e (5 + 3 * j) = BitVec.ofNat W G.arcs[j].capacity := by
    intro j h
    refine ⟨?_, ?_, ?_⟩
    · rw [he5', show 3 + 3 * j = 3 + 3 * j + 0 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 4 + 3 * j = 3 + 3 * j + 1 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
    · rw [he5', show 5 + 3 * j = 3 + 3 * j + 2 by omega, inputWords_getD_arc _ _ _ _ h (by norm_num)]
      simp [arcField]
  have hbx : ∀ v < n, A5.a aX v =
      BitVec.ofNat W (if v ∈ wordShore out1 L n then 1 else 0) := by
    intro v hv
    rw [ha5 aX (by decide) (by decide), ka4, haX v hv]
    exact bit_word out1 L n v hv (ho1 v hv)
  have hby : ∀ v < n, A5.a aY v =
      BitVec.ofNat W (if v ∈ wordShore out2 L n then 1 else 0) := by
    intro v hv
    rw [haY v hv]
    exact bit_word out2 L n v hv (ho2 v hv)
  obtain ⟨t6, A6, E6, he6, ht6⟩ :=
    finishG_spec_stub W O A5 n L G.arcs (wordShore out1 L n) (wordShore out2 L n) hN5 hL5 hM5 rfl
      harc (fun e he => hG.2 e he) hbx hby (win_of hW (N := Ntot) (by omega) hsm)
      (by rw [hp2]; linarith) (by rw [hp1]; linarith)
  refine ⟨cC 1 + (t2 + (t3 + (t4 + (t5 + (t6 + 0))))), A6,
    (HExec.seqs_cons' (HExec.setc _ _ _) (HExec.seqs_cons' (E2 : HExec O (pass false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_cons' E4 (HExec.seqs_cons' (E5 : HExec O (pass true aY P) _ _ _ _)
        (HExec.seqs_cons' E6 (HExec.seqs_nil _))))))).cast rfl (by simp), ?_, ?_⟩
  · intro j; rw [he6 j, he5, ke4]; simp [hA1]
  · set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have qmono : ∀ k, k ≤ Ntot → (KP P + 100000) * (Nat.size k + 2) ^ 2 ≤ Q := by
      intro k hk
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Nat.size_le_size hk; omega) 2)
    have smono : ∀ k, k ≤ Ntot → Nat.size k + 1 ≤ S := by
      intro k hk
      have := Nat.size_le_size hk
      have : Nat.size Ntot + 2 ≤ S := Nat.le_self_pow (by norm_num) _
      omega
    have b2 : t2 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht2 (Nat.mul_le_mul (by omega) (qmono _ (by omega)))
    have b5 : t5 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht5 (Nat.mul_le_mul (by omega) (qmono _ (by omega)))
    have b3 : t3 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N0 (by omega)); simp only [cRes] at ht3; omega
    have b4 : t4 ≤ Q := by
      have := Nat.mul_le_mul_left 200 (smono N1 (by omega)); simp only [cRes] at ht4; omega
    have b6 : t6 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 300 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      have : 300 * (m + n) + 300 ≤ (Ntot + 1) * 300 := by omega
      omega
    have c1 : cC 1 ≤ Q := by rw [cC_1]; omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2 b5; rw [e3] at b6
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wrooted (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (A : St W)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (h0 : DInv I0 A (fun _ => 0) 0) (h1 : DInv I1 A (fun _ => 0) 0)
    (hN : A.v wN = BitVec.ofNat W G.n) (hM : A.v wM = BitVec.ofNat W G.arcs.length)
    (hL : A.v wL = BitVec.ofNat W (3 + 3 * G.arcs.length))
    (hT : A.v fT = BitVec.ofNat W (r + 1))
    (he : ∀ j, A.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0))
    (hr : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time + 1) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (rootedB P) A t tr A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) → A'.e j = A.e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 10) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  set m := G.arcs.length with hm
  set n := G.n with hn
  set L := 3 + 3 * m with hLd
  set Ntot := L + n + time + 0 with hNtot
  have hsm : 300 * (Ntot + 1) ≤ 2 ^ (W - 3) := by rw [hNtot]; linarith
  have hLt : L < 2 ^ (W - 1) := by rw [hp1]; linarith
  set A1 := A.setv wMODE (A.v fT) with hA1
  have hM1 : A1.v wM = BitVec.ofNat W m := by simp [hA1, hM, show wM ≠ wMODE by decide]
  have hN1 : A1.v wN = BitVec.ofNat W n := by simp [hA1, hN, show wN ≠ wMODE by decide]
  have hL1 : A1.v wL = BitVec.ofNat W L := by simp [hA1, hL, show wL ≠ wMODE by decide]
  have he1 : ∀ j, A1.e j = BitVec.ofInt W ((inputWords G (some r)).getD j 0) := by simp [hA1, he]
  obtain ⟨t2, A2, E2, haX, he2, hv2, ha2, -, ht2⟩ :=
    wpass (O := O) hW1 P hP hlen false aX (by decide) A1 m n (inputWords G (some r)) time tr out
      (vm_dinv_setv h0 _ (by decide) _) (vm_dinv_setv h1 _ (by decide) _) hM1 hN1 hL1
      (fun j hj => by rw [he1, inputWords_getD_ge _ _ _ hj]; simp)
      (hmap_of hW1 false A1 L _ (inputWords_length _ _) hLt
        (hws_fwd A1 G (some r) (some r) (by simp [hA1, hT, modeWord]; rw [← BitVec.ofInt_natCast]; push_cast; rfl) he1))
      hr (vbound_of hW (by omega) (by rw [hNtot] at hsm; linarith))
  have hN2 : A2.v wN = BitVec.ofNat W n := by rw [hv2 _ (by decide), hN1]
  have hL2 : A2.v wL = BitVec.ofNat W L := by rw [hv2 _ (by decide), hL1]
  obtain ⟨t3, A3, E3, he3, ht3⟩ :=
    finishR_spec_stub W O A2 n L hN2 hL2 (win_of hW (N := Ntot) (by omega) hsm) (by rw [hp1]; linarith)
  refine ⟨2 + (t2 + (t3 + 0)), A3,
    (HExec.seqs_cons' (HExec.mov _ _ _) (HExec.seqs_cons' (E2 : HExec O (pass false aX P) _ _ _ _)
      (HExec.seqs_cons' E3 (HExec.seqs_nil _)))).cast rfl (by simp), ?_, ?_, ?_⟩
  · intro v hv
    rw [he3, if_pos ⟨by omega, by omega⟩, show L + v - L = v by omega, haX v hv]
  · intro j hj
    rw [he3, if_neg hj, he2]; simp [hA1]
  · set S := (Nat.size Ntot + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQ
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hQ1 : 100000 * S ≤ Q := by rw [hQ, Nat.add_mul]; exact Nat.le_add_left _ _
    have b2 : t2 ≤ (2 * Ntot + 2) * Q :=
      le_trans ht2 (Nat.mul_le_mul (by omega) (le_of_eq (by rw [hQ, hS, hNtot]; rfl)))
    have b3 : t3 ≤ (Ntot + 1) * Q := by
      have : (Ntot + 1) * 100 ≤ (Ntot + 1) * Q := Nat.mul_le_mul_left _ (by omega)
      omega
    have e1 : (5 * Ntot + 10) * Q = 5 * (Ntot * Q) + 10 * Q := by ring
    have e2 : (2 * Ntot + 2) * Q = 2 * (Ntot * Q) + 2 * Q := by ring
    have e3 : (Ntot + 1) * Q = Ntot * Q + Q := by ring
    rw [e1]; rw [e2] at b2; rw [e3] at b3
    generalize Ntot * Q = NQ at *
    omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem wrap_global (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (hG : G.Valid)
    (time1 time2 : ℕ) (tr1 tr2 : List IntegerQuery) (out1 out2 : ℤ → BitVec W)
    (hr1 : WordRun P O 0 (loadWords W (inputWords G (some 0))) time1 tr1 out1)
    (hr2 : WordRun P O 0 (loadWords W (inputWords G.reverse (some 0))) time2 tr2 out2)
    (ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 +
      (G.arcs.map IntegerArc.capacity).sum) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrap P) (initSt W (inputWords G none)) t (tr1 ++ tr2) A' ∧
      (∀ j : ℕ, A'.e j = if 3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n then
          BitVec.ofNat W (if j - (3 + 3 * G.arcs.length) ∈
            (if sumIn G.arcs (wordShore out1 (3 + 3 * G.arcs.length) G.n) ≤
                sumOut G.arcs (wordShore out2 (3 + 3 * G.arcs.length) G.n)
              then wordShore out1 (3 + 3 * G.arcs.length) G.n
              else Finset.range G.n \ wordShore out2 (3 + 3 * G.arcs.length) G.n) then 1 else 0)
        else (initSt W (inputWords G none)).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  have hcs := Nat.zero_le (G.arcs.map IntegerArc.capacity).sum
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, -, ht1⟩ :=
    whdr (O := O) hW (inputWords G none) G.n G.arcs.length 0
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; linarith) (by rw [hp1]; linarith) (by rw [hp1]; linarith)
      (win_of hW (N := 0) (by omega) (by linarith))
  obtain ⟨t2, A2, E2, he2, ht2⟩ :=
    wglobal (O := O) hW P hP hlen G hG A1 time1 time2 tr1 tr2 out1 out2 d0 d1 hN hM hL
      (fun j => by rw [he]; rfl) hr1 hr2 ho1 ho2 hbig
  refine ⟨t1 + ((t2 + 1) + 0), A2,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' (HExec.iteT _ _ _ _ _ _ _ (hD.mpr rfl) E2)
      (HExec.seqs_nil _))).cast rfl (by simp), ?_, ?_⟩
  · intro j; rw [he2 j, he]
  · set Q := (KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2
    have : 1000 ≤ 1990 * Q := by
      have : 1 ≤ Q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    have e1 : (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) * Q =
      (5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 10) * Q + 1990 * Q := by ring
    omega

theorem wrap_rooted (hW : 3 ≤ W) (P : WordProgram) (hP : ∀ ins ∈ P, InsGood W ins)
    (hlen : P.length < 2 ^ (W - 1)) (G : IntegerInput) (r : ℕ) (hr : r < G.n)
    (time : ℕ) (tr : List IntegerQuery) (out : ℤ → BitVec W)
    (hrun : WordRun P O 0 (loadWords W (inputWords G (some r))) time tr out)
    (hbig : 300 * (3 + 3 * G.arcs.length + G.n + time + 1) ≤ 2 ^ (W - 3)) :
    ∃ t A', HExec O (wrap P) (initSt W (inputWords G (some r))) t tr A' ∧
      (∀ v < G.n, A'.e (3 + 3 * G.arcs.length + v) = out ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)) ∧
      (∀ j : ℕ, ¬ (3 + 3 * G.arcs.length ≤ j ∧ j < 3 + 3 * G.arcs.length + G.n) →
        A'.e j = (initSt W (inputWords G (some r))).e j) ∧
      t ≤ (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) *
        ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2) := by
  have hW1 : 1 ≤ W := by omega
  obtain ⟨hp1, hp2⟩ := pow_W3 hW
  obtain ⟨t1, A1, E1, d0, d1, hN, hM, hL, hT, hD, he, -, ht1⟩ :=
    whdr (O := O) hW (inputWords G (some r)) G.n G.arcs.length (r + 1)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp)
      (by rw [inputWords_getD_lt3 _ _ _ (by norm_num)]; simp [modeWord])
      (by rw [hp1]; linarith) (by rw [hp1]; linarith) (by rw [hp1]; linarith)
      (win_of hW (N := 0) (by omega) (by linarith))
  obtain ⟨t2, A2, E2, hv2, hz2, ht2⟩ :=
    wrooted (O := O) hW P hP hlen G r A1 time tr out d0 d1 hN hM hL hT
      (fun j => by rw [he]; rfl) hrun hbig
  refine ⟨t1 + ((t2 + 5) + 0), A2,
    (HExec.seqs_cons' E1 (HExec.seqs_cons' (HExec.iteF _ _ _ _ _ _ _
      (fun h => by have := hD.mp h; omega) E2) (HExec.seqs_nil _))).cast rfl (by simp), hv2,
    fun j hj => by rw [hz2 j hj, he], ?_⟩
  set Q := (KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time + 0) + 2) ^ 2
  have : 1000 ≤ 1990 * Q := by
    have : 1 ≤ Q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have e1 : (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 2000) * Q =
    (5 * (3 + 3 * G.arcs.length + G.n + time + 0) + 10) * Q + 1990 * Q := by ring
  omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

def WrapTimeBound : Prop :=
  ∀ (K : ℕ) (CP : ℝ) (kP p q : ℕ), 0 < CP →
    ∃ CQ : ℝ, 0 < CQ ∧ ∀ (G : IntegerInput), G.Valid → G.polynomial p q →
      ∀ time1 time2 : ℕ,
        ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        (((5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
            ((K + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) +
            1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CQ * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length (kP + 2)

def WrapWordBound : Prop :=
  ∀ (CP : ℝ) (kP p q : ℕ), 0 < CP →
    ∃ B0 : ℕ, 0 < B0 ∧ ∀ (G : IntegerInput), G.Valid → G.polynomial p q →
      ∀ time1 time2 : ℕ,
        ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
          CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
            polylog G.n G.arcs.length kP →
        ∀ W ≥ B0 * (Nat.log2 G.n + 1),
          3 ≤ W ∧ 300 * (3 + 3 * G.arcs.length + G.n + time1 + time2 + 1 + G.n ^ (p + q)) ≤
            2 ^ (W - 3)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_n_ge (G : IntegerInput) (hv : G.Valid) : 2 ≤ G.n := hv.1

theorem wb_support (G : IntegerInput) : supportSize G ≤ G.n + G.n ^ 2 := by
  classical
  unfold supportSize
  rw [coalesce_length_eq_card]
  have h1 := Finset.card_filter_le (G.network.vertices ×ˢ G.network.vertices) (fun p =>
      p.1 ≠ p.2 ∧ p.2 ≠ G.n ∧ 0 < weight G.network {p.1} {p.2})
  rw [Finset.card_product] at h1
  have : G.network.vertices.card = G.n := by simp [IntegerInput.network]
  rw [this] at h1
  have : G.n * G.n = G.n ^ 2 := by ring
  omega

theorem wb_R_le (G : IntegerInput) (hv : G.Valid) :
    (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length ≤
      4 * (2 + (G.n : ℝ) + G.arcs.length) ^ 3 := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hs : (supportSize G : ℝ) ≤ G.n + (G.n : ℝ) ^ 2 := by exact_mod_cast wb_support G
  have hsq : Real.sqrt G.n ≤ G.n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  set X := 2 + (G.n : ℝ) + G.arcs.length with hX
  have hnX : (G.n : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1 : (supportSize G : ℝ) * Real.sqrt G.n ≤ (G.n + (G.n : ℝ) ^ 2) * G.n :=
    mul_le_mul hs hsq (Real.sqrt_nonneg _) (by positivity)
  have h2 : (G.n + (G.n : ℝ) ^ 2) * G.n ≤ (X + X ^ 2) * X :=
    mul_le_mul (by nlinarith) hnX (by positivity) (by positivity)
  have h3 : X ≤ X ^ 3 := by nlinarith
  have h4 : X ^ 2 ≤ X ^ 3 := by nlinarith
  nlinarith

theorem wb_log_ge (G : IntegerInput) (hv : G.Valid) :
    1 ≤ Real.log (2 + (G.n : ℝ) + G.arcs.length) := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; norm_num at this; linarith

theorem wb_log_le (G : IntegerInput) :
    Real.log (2 + (G.n : ℝ) + G.arcs.length) ≤ 2 + (G.n : ℝ) + G.arcs.length := by
  have hm : (0 : ℝ) ≤ G.arcs.length := by positivity
  have hn : (0 : ℝ) ≤ G.n := by positivity
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + (G.n : ℝ) + G.arcs.length by linarith)
  linarith

theorem wb_Ntot (G : IntegerInput) (CP : ℝ) (kP time1 time2 : ℕ)
    (h1 : ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
      CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP)
    (h2 : ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
      CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP) :
    ((3 + 3 * G.arcs.length + G.n + time1 + time2 : ℕ) : ℝ) ≤
      2 * (CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP) := by
  have : ((3 + 3 * G.arcs.length + G.n + time1 + time2 : ℕ) : ℝ) ≤
      ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) +
        ((time2 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) := by
    push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ G.arcs.length),
      (by positivity : (0 : ℝ) ≤ G.n)]
  linarith

theorem wb_Ntot_poly (G : IntegerInput) (hv : G.Valid) (CP : ℝ) (hCP : 0 < CP) (kP : ℕ)
    (N : ℕ) (hN : (N : ℝ) ≤ 2 * (CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
        polylog G.n G.arcs.length kP)) :
    (N : ℝ) ≤ 8 * CP * (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3) := by
  have hR := wb_R_le G hv
  have hL1 := wb_log_ge G hv
  have hL2 := wb_log_le G
  set X := 2 + (G.n : ℝ) + G.arcs.length
  set R := (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length
  have hR0 : 0 ≤ R := by positivity
  have hp : polylog G.n G.arcs.length kP ≤ X ^ kP := by
    unfold polylog; exact pow_le_pow_left₀ (by linarith) hL2 _
  have hp0 : 0 ≤ polylog G.n G.arcs.length kP := by unfold polylog; positivity
  calc (N : ℝ) ≤ 2 * (CP * R * polylog G.n G.arcs.length kP) := hN
    _ ≤ 2 * (CP * (4 * X ^ 3) * X ^ kP) := by gcongr
    _ = 8 * CP * X ^ (kP + 3) := by ring

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_size_le (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.size N : ℕ) : ℝ) ≤ 1 + Real.log N / Real.log 2 := by
  have hs : 0 < Nat.size N := Nat.size_pos.mpr (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.size N = k + 1 := ⟨Nat.size N - 1, by omega⟩
  have h2 : 2 ^ k ≤ N := by
    by_contra h; push Not at h
    have := Nat.size_le.mpr h; omega
  have h2r : (2 : ℝ) ^ k ≤ N := by exact_mod_cast h2
  have hl : (k : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hk]; push_cast
  have : (k : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; exact hl
  linarith

theorem wrap_time_bound : WrapTimeBound := by
  intro K CP kP p q hCP
  set a := |Real.log (8 * CP)| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := 3 + (a + kP + 3) / Real.log 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(10 * CP + 2000) * (K + 100000) * c ^ 2 + 1 + CP, by positivity, ?_⟩
  intro G hv hpoly time1 time2 h1 h2
  have hN := wb_Ntot G CP kP time1 time2 h1 h2
  have hNp := wb_Ntot_poly G hv CP hCP kP _ hN
  set N := 3 + 3 * G.arcs.length + G.n + time1 + time2 with hNdef
  have hL1 := wb_log_ge G hv
  set X := 2 + (G.n : ℝ) + G.arcs.length with hX
  set Λ := Real.log X with hΛ
  set R := (supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length with hR
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ G.arcs.length := by positivity
    linarith
  have hR2 : 2 ≤ R := by
    have : 0 ≤ (supportSize G : ℝ) * Real.sqrt G.n := by positivity
    have : (0 : ℝ) ≤ G.arcs.length := by positivity
    linarith
  have hpl : polylog G.n G.arcs.length kP = Λ ^ kP := rfl
  have hpl2 : polylog G.n G.arcs.length (kP + 2) = Λ ^ kP * Λ ^ 2 := by
    show Λ ^ (kP + 2) = _; ring
  have hΛk : 1 ≤ Λ ^ kP := one_le_pow₀ hL1
  set Q := R * Λ ^ kP with hQ
  have hQ1 : 1 ≤ Q := by nlinarith
  clear_value Q R Λ X

  have hN1 : 1 ≤ N := by omega
  have hsz := wb_size_le N hN1
  clear_value N
  have hlogN : Real.log N ≤ (a + kP + 3) * Λ := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h8 : (0 : ℝ) < 8 * CP := by positivity
    have := Real.log_le_log hpos hNp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have : Real.log (8 * CP) ≤ a := le_abs_self _
    have hΛ0 : 0 ≤ Λ := by linarith
    have : a ≤ a * Λ := by nlinarith
    push_cast at *
    nlinarith
  have hsz2 : ((Nat.size N : ℕ) : ℝ) + 2 ≤ c * Λ := by
    have : Real.log N / Real.log 2 ≤ (a + kP + 3) / Real.log 2 * Λ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]; linarith
    have : (3 : ℝ) ≤ 3 * Λ := by linarith
    rw [hc]; nlinarith
  have hsq : (((Nat.size N : ℕ) : ℝ) + 2) ^ 2 ≤ c ^ 2 * Λ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsz2 2

  have e1 : (5 * (N : ℝ) + 2000) ≤ (10 * CP + 2000) * Q := by
    have : (N : ℝ) ≤ 2 * (CP * Q) := by rw [hpl] at hN; rw [hQ]; linarith
    linarith
  have e3 : (1 + ((3 + 3 * G.arcs.length : ℕ) : ℝ) + G.n) ≤ (1 + CP) * Q := by
    have : ((time1 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤ CP * Q := by
      have h1' := h1; rw [hpl] at h1'; rw [hQ]; linarith
    push_cast at this ⊢
    have : (0 : ℝ) ≤ time1 := by positivity
    linarith
  have hK : (0 : ℝ) ≤ K + 100000 := by positivity
  have prod : (5 * (N : ℝ) + 2000) * ((K + 100000) * (((Nat.size N : ℕ) : ℝ) + 2) ^ 2) ≤
      (10 * CP + 2000) * Q * ((K + 100000) * (c ^ 2 * Λ ^ 2)) :=
    mul_le_mul e1 (mul_le_mul_of_nonneg_left hsq hK) (by positivity) (by positivity)
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hL1
  have hQΛ : (1 + CP) * Q ≤ (1 + CP) * (Q * Λ ^ 2) := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hΛ2) (by linarith)
  rw [hpl2]
  have goal_eq : ((10 * CP + 2000) * (K + 100000) * c ^ 2 + 1 + CP) * R * (Λ ^ kP * Λ ^ 2) =
      (10 * CP + 2000) * Q * ((K + 100000) * (c ^ 2 * Λ ^ 2)) + (1 + CP) * (Q * Λ ^ 2) := by
    rw [hQ]; ring
  rw [goal_eq]
  push_cast at prod e3 ⊢
  linarith

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact

theorem wb_N_nat (G : IntegerInput) (hv : G.Valid) (p : ℕ) (hm : G.arcs.length ≤ G.n ^ p)
    (CP : ℝ) (hCP : 0 < CP) (kP N : ℕ)
    (hNp : (N : ℝ) ≤ 8 * CP * (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3)) :
    N ≤ ⌈8 * CP * 3 ^ (kP + 3)⌉₊ * G.n ^ ((p + 1) * (kP + 3)) := by
  have hn : (2 : ℝ) ≤ G.n := by exact_mod_cast wb_n_ge G hv
  have hn1 : (1 : ℝ) ≤ G.n := by linarith
  have hmr : (G.arcs.length : ℝ) ≤ (G.n : ℝ) ^ p := by exact_mod_cast hm
  have h1 : (G.n : ℝ) ^ p ≤ (G.n : ℝ) ^ (p + 1) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : (G.n : ℝ) ≤ (G.n : ℝ) ^ (p + 1) := by
    calc (G.n : ℝ) = (G.n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)
  have hX : 2 + (G.n : ℝ) + G.arcs.length ≤ 3 * (G.n : ℝ) ^ (p + 1) := by linarith
  have hX0 : (0 : ℝ) ≤ 2 + (G.n : ℝ) + G.arcs.length := by positivity
  have hXp : (2 + (G.n : ℝ) + G.arcs.length) ^ (kP + 3) ≤
      3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by
    calc _ ≤ (3 * (G.n : ℝ) ^ (p + 1)) ^ (kP + 3) := pow_le_pow_left₀ hX0 hX _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hce := Nat.le_ceil (8 * CP * 3 ^ (kP + 3))
  have : (N : ℝ) ≤ (⌈8 * CP * 3 ^ (kP + 3)⌉₊ : ℝ) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by
    calc (N : ℝ) ≤ 8 * CP * (3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3))) :=
          le_trans hNp (mul_le_mul_of_nonneg_left hXp (by positivity))
      _ = 8 * CP * 3 ^ (kP + 3) * (G.n : ℝ) ^ ((p + 1) * (kP + 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hce (by positivity)
  exact_mod_cast this

theorem wrap_word_bound : WrapWordBound := by
  intro CP kP p q hCP
  obtain ⟨A, hA⟩ : ∃ A, A = ⌈8 * CP * 3 ^ (kP + 3)⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * (kP + 3) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = D + p + q := ⟨_, rfl⟩
  obtain ⟨c0, hc0d⟩ : ∃ c0, c0 = Nat.log2 (300 * (A + 2)) + 1 := ⟨_, rfl⟩
  refine ⟨E + c0 + 3, by omega, ?_⟩
  intro G hv hpoly time1 time2 h1 h2 W hW
  have hn2 := wb_n_ge G hv
  have hN := wb_Ntot G CP kP time1 time2 h1 h2
  have hNp := wb_Ntot_poly G hv CP hCP kP _ hN
  have hNn := wb_N_nat G hv p hpoly.1 CP hCP kP _ hNp
  rw [← hA, ← hD] at hNn
  obtain ⟨N, hNd⟩ : ∃ N, N = 3 + 3 * G.arcs.length + G.n + time1 + time2 := ⟨_, rfl⟩
  rw [← hNd] at hNn ⊢
  obtain ⟨n, hnd⟩ : ∃ n, n = G.n := ⟨_, rfl⟩
  rw [← hnd] at hNn hW hn2 ⊢
  have hn1 : 1 ≤ n := by omega
  have e1 : n ^ D ≤ n ^ E := Nat.pow_le_pow_right hn1 (by omega)
  have e2 : n ^ (p + q) ≤ n ^ E := Nat.pow_le_pow_right hn1 (by omega)
  have e3 : 1 ≤ n ^ E := Nat.one_le_pow _ _ (by omega)
  have e4 : A * n ^ D ≤ A * n ^ E := Nat.mul_le_mul_left _ e1
  have key : 300 * (N + 1 + n ^ (p + q)) ≤ 300 * (A + 2) * n ^ E := by
    have : 300 * (A + 2) * n ^ E = 300 * (A * n ^ E) + 600 * n ^ E := by ring
    rw [this]; generalize A * n ^ E = AZ at *; generalize n ^ E = Z at *; omega
  have hc0 : 300 * (A + 2) < 2 ^ c0 := by rw [hc0d]; exact Nat.lt_log2_self
  obtain ⟨l, hld⟩ : ∃ l, l = Nat.log2 n := ⟨_, rfl⟩
  rw [← hld] at hW
  have hnl : n < 2 ^ (l + 1) := by rw [hld]; exact Nat.lt_log2_self
  have hnE : n ^ E ≤ 2 ^ ((l + 1) * E) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (le_of_lt hnl) E
  have hWl : (l + 1) * E + c0 + 3 ≤ W := by
    have a : c0 + 3 ≤ (c0 + 3) * (l + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have b : (E + c0 + 3) * (l + 1) = (l + 1) * E + (c0 + 3) * (l + 1) := by ring
    omega
  refine ⟨by omega, ?_⟩
  calc 300 * (N + 1 + n ^ (p + q)) ≤ 300 * (A + 2) * n ^ E := key
    _ ≤ 2 ^ c0 * 2 ^ ((l + 1) * E) := Nat.mul_le_mul (le_of_lt hc0) hnE
    _ = 2 ^ ((l + 1) * E + c0) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

def insMag : WordInstruction → ℕ
  | .scalar (.one a) => a.natAbs
  | .scalar (.add a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.sub a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.mul a b c) => a.natAbs + b.natAbs + c.natAbs
  | .scalar (.load a b) => a.natAbs + b.natAbs
  | .scalar (.store a b) => a.natAbs + b.natAbs
  | .scalar (.bltz a _) => a.natAbs
  | .scalar .accept => 0
  | .scalar .reject => 0
  | .flow r s => r.natAbs + s.natAbs

def PMag (P : WordProgram) : ℕ := (P.map insMag).sum + P.length

theorem inR_of_natAbs {a : ℤ} (h : a.natAbs < 2 ^ (W - 1)) : InR W a := by
  have h' : (a.natAbs : ℤ) < 2 ^ (W - 1) := by exact_mod_cast h
  constructor <;> omega

theorem pgood (P : WordProgram) (h : PMag P < 2 ^ (W - 1)) :
    (∀ ins ∈ P, InsGood W ins) ∧ P.length < 2 ^ (W - 1) := by
  refine ⟨fun ins hi => ?_, by unfold PMag at h; omega⟩
  have hle : insMag ins ≤ (P.map insMag).sum := List.le_sum_of_mem (List.mem_map_of_mem hi)
  have hm : insMag ins < 2 ^ (W - 1) := by unfold PMag at h; omega
  rcases ins with i | ⟨r, s⟩
  · cases i <;> simp only [insMag, InsGood] at hm ⊢ <;>
      first
      | trivial
      | exact inR_of_natAbs (by omega)
      | exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩
      | exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩
  · simp only [insMag, InsGood] at hm ⊢
    exact ⟨inR_of_natAbs (by omega), inR_of_natAbs (by omega)⟩

theorem capsum_le (G : IntegerInput) (p q : ℕ) (h : G.polynomial p q) :
    (G.arcs.map IntegerArc.capacity).sum ≤ G.n ^ (p + q) := by
  have h1 : (G.arcs.map IntegerArc.capacity).sum ≤ (G.arcs.map IntegerArc.capacity).length • G.n ^ q :=
    List.sum_le_card_nsmul _ _ (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact h.2 e he)
  rw [List.length_map, smul_eq_mul] at h1
  rw [pow_add]
  exact le_trans h1 (Nat.mul_le_mul_right _ h.1)

theorem rev_n (G : IntegerInput) : G.reverse.n = G.n := rfl

theorem rev_len (G : IntegerInput) : G.reverse.arcs.length = G.arcs.length := by
  simp [IntegerInput.reverse]

theorem rev_valid {G : IntegerInput} (hG : G.Valid) : G.reverse.Valid := by
  refine ⟨hG.1, fun e he => ?_⟩
  simp only [IntegerInput.reverse, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact ⟨(hG.2 a ha).2, (hG.2 a ha).1⟩

theorem rev_poly {G : IntegerInput} {p q : ℕ} (h : G.polynomial p q) : G.reverse.polynomial p q := by
  refine ⟨by rw [rev_len, rev_n]; exact h.1, fun e he => ?_⟩
  simp only [IntegerInput.reverse, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact h.2 a ha

theorem cut_sumIn (G : IntegerInput) (hG : G.Valid) (X : Finset ℕ) :
    cut G.network X = (sumIn G.arcs X : ℝ) := by
  unfold cut weight IntegerInput.network sumIn
  simp only [List.map_map]
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have := (hG.2 e he).1
  simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.tail ∈ X <;> by_cases h2 : e.head ∈ X <;> simp [h1, h2, this]

theorem cut_sumOut (G : IntegerInput) (hG : G.Valid) (Y : Finset ℕ) :
    cut G.network (G.network.vertices \ Y) = (sumOut G.arcs Y : ℝ) := by
  unfold cut weight IntegerInput.network sumOut
  simp only [List.map_map]
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have h3 := (hG.2 e he).1
  have h4 := (hG.2 e he).2
  simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_range]
  by_cases h1 : e.tail ∈ Y <;> by_cases h2 : e.head ∈ Y <;> simp [h1, h2, h3, h4]

theorem flowVolume_append (a b : List IntegerQuery) :
    flowVolume (a ++ b) = flowVolume a + flowVolume b := by
  simp [flowVolume, List.map_append, List.sum_append]

theorem polylog_ge_one (n m k : ℕ) (hn : 2 ≤ n) : 1 ≤ polylog n m k := by
  unfold polylog
  have : 1 ≤ Real.log (2 + (n : ℝ) + m) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have : (4 : ℝ) ≤ 2 + n + m := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    linarith
  exact one_le_pow₀ this

theorem polylog_mono (n m k : ℕ) (hn : 2 ≤ n) : polylog n m k ≤ polylog n m (k + 2) := by
  unfold polylog
  have h1 : 1 ≤ Real.log (2 + (n : ℝ) + m) := by
    have := polylog_ge_one n m 1 hn; unfold polylog at this; simpa using this
  exact pow_le_pow_right₀ h1 (by omega)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option maxRecDepth 20000

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem scale3 {a s r pl pl' CQ CP : ℝ} (hCQ : 0 < CQ) (hCP : 0 < CP) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hp0 : 0 ≤ pl) (hp : pl ≤ pl') (ha : a ≤ CP * s * r * pl) : a ≤ (CQ + 2 * CP) * s * r * pl' := by
  have h1 : 0 ≤ s * r := mul_nonneg hs hr
  have h2 : CP * (s * r) * pl ≤ CP * (s * r) * pl' := mul_le_mul_of_nonneg_left hp (by positivity)
  have h3 : 0 ≤ (CQ + CP) * (s * r) * pl' := by have := le_trans hp0 hp; positivity
  calc a ≤ CP * s * r * pl := ha
    _ = CP * (s * r) * pl := by ring
    _ ≤ CP * (s * r) * pl' := h2
    _ ≤ (CQ + 2 * CP) * s * r * pl' := by nlinarith

theorem sum_le2 {a b Y pl pl' CQ CP : ℝ} (hCQ : 0 < CQ) (hCP : 0 < CP) (hY : 0 ≤ Y)
    (hp0 : 0 ≤ pl) (hp : pl ≤ pl') (ha : a ≤ CP * Y * pl) (hb : b ≤ CP * Y * pl) :
    a + b ≤ (CQ + 2 * CP) * Y * pl' := by
  have h2 : CP * Y * pl ≤ CP * Y * pl' := mul_le_mul_of_nonneg_left hp (by positivity)
  have h3 : 0 ≤ CQ * Y * pl' := by have := le_trans hp0 hp; positivity
  nlinarith

theorem global_candidate_main (P : WordProgram) (hP : RootedHeadlineReduction P) :
    ∃ Q : WordProgram, CandidateReduction Q := by
  obtain ⟨hO, hR⟩ := hP
  refine ⟨Stmt.prog hcfg (wrap P).compile, hO, fun p q => ?_⟩
  obtain ⟨BP, CP, kP, hBP, hCP, hRun⟩ := hR p q
  obtain ⟨CQ, hCQ, htime⟩ := wrap_time_bound (KP P) CP kP p q hCP
  obtain ⟨B0, hB0, hword⟩ := wrap_word_bound CP kP p q hCP
  refine ⟨B0 + BP + PMag P + 3, CQ + 2 * CP, kP + 2, by omega, by positivity, ?_⟩
  intro G mode hG hmode hpoly W hW O hO'
  have hn2 : 2 ≤ G.n := hG.1
  have hWB : ∀ B, B ≤ B0 + BP + PMag P + 3 → W ≥ B * (Nat.log2 G.n + 1) :=
    fun B hB => le_trans (Nat.mul_le_mul_right _ hB) hW
  have hWP : PMag P + 3 ≤ W := le_trans (by nlinarith) hW
  have hPg := pgood (W := W) P (by
    calc PMag P < 2 ^ (PMag P) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpl1 := polylog_ge_one G.n G.arcs.length kP hn2
  have hplm := polylog_mono G.n G.arcs.length kP hn2
  have hX0 : 0 ≤ ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) := by
    have := Nat.cast_nonneg (α := ℝ) (supportSize G); positivity
  have hcs := capsum_le G p q hpoly
  have hL : ∀ md : Option ℕ, (inputWords G md).length = 3 + 3 * G.arcs.length :=
    fun md => inputWords_length G md
  cases mode with
  | none =>
    obtain ⟨time1, tr1, out1, hr1, hout1, hfv1, ht1, hl1, hq1⟩ :=
      hRun G 0 hG (by omega) hpoly W (hWB BP (by omega)) O hO'
    rw [hL] at ht1
    obtain ⟨time2, tr2, out2, hr2, hout2, hfv2, ht2, hl2, hq2⟩ :=
      hRun G.reverse 0 (rev_valid hG) (by rw [rev_n]; omega) (rev_poly hpoly) W
        (by rw [rev_n]; exact hWB BP (by omega)) O hO'
    rw [inputWords_length, rev_n, rev_len, supportSize_reverse] at ht2
    rw [rev_n, rev_len, supportSize_reverse] at hfv2
    rw [rev_n, rev_len] at hl2
    obtain ⟨hW3, hbig⟩ := hword G hG hpoly time1 time2 ht1 ht2 W (hWB B0 (by omega))
    have ho1 : ∀ v < G.n, (out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1 := by
      have := hout1.1; simp only [hL] at this; exact this
    have ho2 : ∀ v < G.n, (out2 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ)).toNat ≤ 1 := by
      have := hout2.1; simp only [inputWords_length, rev_len, rev_n] at this; exact this
    obtain ⟨t, A', E, heA, htA⟩ := wrap_global (O := O) hW3 P hPg.1 hPg.2 G hG time1 time2 tr1 tr2
      out1 out2 hr1 hr2 ho1 ho2 (by
        have := Nat.mul_le_mul_left 300 hcs; omega)
    obtain ⟨m', hex, hrep⟩ := HExec.sim E _ (initSt_rep (W := W) (inputWords G none))
    have hrun := Stmt.prog_run hcfg (by omega) hex
    refine ⟨t + 1, tr1 ++ tr2, m', hrun, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨wordShore out1 (3 + 3 * G.arcs.length) G.n, wordShore out2 (3 + 3 * G.arcs.length) G.n,
        ?_, ?_, ?_⟩
      · have := hout1.2; simp only [CorrectShore, hL] at this; exact this
      · have := hout2.2
        simp only [CorrectShore, inputWords_length, rev_len, rev_n, IntegerInput.reverse_network] at this
        exact this
      · intro v
        set Xs := wordShore out1 (3 + 3 * G.arcs.length) G.n
        set Ys := wordShore out2 (3 + 3 * G.arcs.length) G.n
        have hc : (cut G.network Xs ≤ cut G.network (G.network.vertices \ Ys)) ↔
            sumIn G.arcs Xs ≤ sumOut G.arcs Ys := by
          rw [cut_sumIn G hG, cut_sumOut G hG, Nat.cast_le]
        rw [hL, hrep.2.2, heA]
        by_cases hv : v < G.n
        · rw [if_pos ⟨by omega, by omega⟩, show 3 + 3 * G.arcs.length + v - (3 + 3 * G.arcs.length) = v by
            omega]
          by_cases hcc : sumIn G.arcs Xs ≤ sumOut G.arcs Ys
          · rw [if_pos hcc, if_pos (hc.mpr hcc)]
          · rw [if_neg hcc, if_neg (mt hc.mp hcc)]; rfl
        · rw [if_neg (by omega)]
          simp only [initSt]
          rw [inputWords_getD_ge _ _ _ (by omega)]
          have hx : v ∉ Xs := by
            simp only [Xs, wordShore, Finset.mem_filter, Finset.mem_range]; omega
          have hy : v ∉ G.network.vertices \ Ys := by
            simp only [Finset.mem_sdiff, IntegerInput.network, Finset.mem_range]; omega
          split_ifs <;> simp_all
    · rw [flowVolume_append]; push_cast
      have := sum_le2 hCQ hCP (a := (flowVolume tr1 : ℝ)) (b := (flowVolume tr2 : ℝ))
        (Y := (supportSize G : ℝ) * Real.sqrt G.n) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        (by positivity) hplm
        (by linarith) (by linarith)
      linarith
    · have hT := htime G hG hpoly time1 time2 ht1 ht2
      rw [hL]
      have htA' : (t : ℝ) ≤ (((5 * (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2000) *
          ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + time2) + 2) ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast htA
      have hnn : 0 ≤ 2 * CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
          polylog G.n G.arcs.length (kP + 2) := by
        have := le_trans (by positivity) hplm
        exact mul_nonneg (mul_nonneg (by positivity) hX0) this
      push_cast at hT htA' ⊢
      linarith
    · rw [List.length_append]; push_cast
      have := sum_le2 hCQ hCP (a := (tr1.length : ℝ)) (b := (tr2.length : ℝ))
        (Y := Real.sqrt G.n) (by positivity) (by positivity) hplm (by linarith) (by linarith)
      linarith
    · intro Qr hQr
      rw [List.mem_append] at hQr
      have hn0 : (0 : ℝ) ≤ G.n := by positivity
      have hs0 : (0 : ℝ) ≤ supportSize G := Nat.cast_nonneg _
      rcases hQr with hQr | hQr
      · obtain ⟨a, b⟩ := hq1 Qr hQr
        exact ⟨le_trans a (mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hn0),
          le_trans b (mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hs0)⟩
      · obtain ⟨a, b⟩ := hq2 Qr hQr
        have a' : (Qr.graph.n : ℝ) ≤ CP * G.n := a
        have b' : (Qr.graph.arcs.length : ℝ) ≤ CP * supportSize G := by
          rw [← supportSize_reverse]; exact b
        have c1 : CP * (G.n : ℝ) ≤ (CQ + 2 * CP) * G.n :=
          mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hn0
        have c2 : CP * (supportSize G : ℝ) ≤ (CQ + 2 * CP) * supportSize G :=
          mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hs0
        exact ⟨le_trans a' c1, le_trans b' c2⟩
  | some r =>
    obtain ⟨time1, tr1, out1, hr1, hout1, hfv1, ht1, hl1, hq1⟩ :=
      hRun G r hG hmode hpoly W (hWB BP (by omega)) O hO'
    rw [hL] at ht1
    have ht0 : ((0 + (3 + 3 * G.arcs.length) + G.n : ℕ) : ℝ) ≤
        CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
          polylog G.n G.arcs.length kP :=
      le_trans (by exact_mod_cast (by omega)) ht1
    obtain ⟨hW3, hbig⟩ := hword G hG hpoly time1 0 ht1 ht0 W (hWB B0 (by omega))
    obtain ⟨t, A', E, hvA, hzA, htA⟩ := wrap_rooted (O := O) hW3 P hPg.1 hPg.2 G r hmode time1 tr1
      out1 hr1 (by omega)
    obtain ⟨m', hex, hrep⟩ := HExec.sim E _ (initSt_rep (W := W) (inputWords G (some r)))
    have hrun := Stmt.prog_run hcfg (by omega) hex
    refine ⟨t + 1, tr1, m', hrun, ?_, ?_, ?_, ?_, ?_⟩
    · have heq : ∀ v < G.n, m' ((3 + 3 * G.arcs.length + v : ℕ) : ℤ) =
          out1 ((3 + 3 * G.arcs.length + v : ℕ) : ℤ) := fun v hv => by rw [hrep.2.2, hvA v hv]
      show WordOutput G (some r) m'
      have hws : wordShore m' (inputWords G (some r)).length G.n =
          wordShore out1 (inputWords G (some r)).length G.n := by
        unfold wordShore; apply Finset.filter_congr; intro v hv
        rw [Finset.mem_range] at hv; rw [hL, heq v hv]
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [hL, heq v hv]; have := hout1.1 v hv; simp only [hL] at this; exact this
      · show CorrectShore G (some r) (wordShore m' (inputWords G (some r)).length G.n)
        rw [hws]; exact hout1.2
    · exact scale3 hCQ hCP (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (by positivity) hplm hfv1
    · have hT := htime G hG hpoly time1 0 ht1 ht0
      rw [hL]
      have htA' : (t : ℝ) ≤ (((5 * (3 + 3 * G.arcs.length + G.n + time1 + 0) + 2000) *
          ((KP P + 100000) * (Nat.size (3 + 3 * G.arcs.length + G.n + time1 + 0) + 2) ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast htA
      have hnn : 0 ≤ 2 * CP * ((supportSize G : ℝ) * Real.sqrt G.n + G.n + G.arcs.length) *
          polylog G.n G.arcs.length (kP + 2) := by
        have := le_trans (by positivity) hplm
        exact mul_nonneg (mul_nonneg (by positivity) hX0) this
      push_cast at hT htA' ⊢
      linarith only [hT, htA', hnn]
    · have := sum_le2 hCQ hCP (a := (tr1.length : ℝ)) (b := 0)
        (Y := Real.sqrt G.n) (by positivity) (by positivity) hplm hl1
        (by have := Real.sqrt_nonneg (G.n : ℝ); positivity)
      linarith only [this]
    · intro Qr hQr
      have hn0 : (0 : ℝ) ≤ G.n := by positivity
      have hs0 : (0 : ℝ) ≤ supportSize G := Nat.cast_nonneg _
      obtain ⟨a, b⟩ := hq1 Qr hQr
      exact ⟨le_trans a (mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hn0),
        le_trans b (mul_le_mul_of_nonneg_right (by linarith only [hCQ, hCP]) hs0)⟩

end ChenCapacityTerminals.Exact.HV

end

open ChenCapacityTerminals.Exact in
theorem solution (P : WordProgram) (hP : RootedHeadlineReduction P) :
    ∃ Q : WordProgram, CandidateReduction Q :=
  ChenCapacityTerminals.Exact.HV.global_candidate_main P hP
