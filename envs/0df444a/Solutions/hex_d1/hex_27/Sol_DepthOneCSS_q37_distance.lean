-- Prove2me | solution 1 for DepthOneCSS.q37_distance
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:51.475168+00:00
-- url     : https://prove2.me/submissions/55e51822-9bab-4fba-9beb-4d0977d43365

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix

open DepthOneCSS

namespace Q37Aux

abbrev V := BVec (Fin 37)

def vecOf (m : ℕ) : V := fun i => if m.testBit i.val then 1 else 0

def pcR : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => m % 2 + pcR k (m / 2)

lemma vecOf_xor (a b : ℕ) : vecOf (a ^^^ b) = vecOf a + vecOf b := by
  funext i
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma vecOf_zero : vecOf 0 = 0 := by
  funext i; simp [vecOf]

lemma pcR_eq (k m : ℕ) : pcR k m = ∑ i : Fin k, (if m.testBit i.val then 1 else 0) := by
  induction k generalizing m with
  | zero => simp [pcR]
  | succ k ih =>
    rw [pcR, ih, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.testBit_succ]

lemma wt_vecOf (m : ℕ) : wt (vecOf m) = pcR 37 m := by
  rw [pcR_eq]
  unfold wt supp
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold vecOf
  cases m.testBit i.val <;> simp

lemma dot_vecOf (a b : ℕ) : vecOf a ⬝ᵥ vecOf b = ((pcR 37 (a &&& b) : ℕ) : ZMod 2) := by
  rw [pcR_eq]
  unfold dotProduct vecOf
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.testBit_land]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma natCast_zmod2_eq_one (n : ℕ) : ((n : ℕ) : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide


def XL : List ℕ := [393216, 4294968320, 8589936640, 17179873280, 68719493120, 1179654, 2129929, 33620001, 117440528, 142606416, 3221226240, 34896617600, 276299840, 35458654464, 12885246128, 21485324806, 2215797824, 705960192]
def ZL : List ℕ := [6, 32776, 65568, 4718592, 268959744, 142607104, 167772208, 2684363008, 3305111552, 20979920, 68550736, 94404672, 103809027, 5368718976, 34946973697, 42949675904, 53150224896, 106300457088]
def XbarN : ℕ := 2162806
def ZbarN : ℕ := 1610711425
def IX1 : Fin 19 → Fin 37 := ![0, 1, 3, 4, 5, 14, 17, 20, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36]
def JX1 : Fin 18 → Fin 37 := ![2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 35]
def gX1L : List ℕ := [34362102977, 2372422, 34360038600, 34395400144, 34395722976, 32640, 393216, 3158848, 8662336, 34445731776, 34529872576, 273167104, 34896617600, 35450522688, 36524265280, 4294968320, 8589936640, 17179873280, 68719492992]
def yX1L : List ℕ := [1, 6466, 147778, 154520, 154552, 156130, 163872, 203514, 154392, 2, 4, 7490, 16, 4160, 24, 256, 64, 16706]
def IX2 : Fin 19 → Fin 37 := ![0, 2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 24, 25, 35, 36]
def JX2 : Fin 18 → Fin 37 := ![1, 3, 4, 5, 14, 17, 19, 20, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34]
def gX2L : List ℕ := [8054243329, 1179654, 142606416, 27054440592, 10813980928, 9740239360, 4294968320, 8589936640, 17179873280, 6653370384, 19932430344, 22759424032, 393216, 22617931776, 23032643600, 20023754768, 20107640832, 68182622208, 68719493120]
def yX2L : List ℕ := [1, 2, 512, 4, 133988, 5633, 8, 6757, 612, 2660, 580, 24, 16384, 19428, 16512, 27620, 32768, 68580]
def IZ1 : Fin 19 → Fin 37 := ![0, 2, 8, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36]
def JZ1 : Fin 18 → Fin 37 := ![1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 20, 21, 28, 29, 31]
def gZ1L : List ℕ := [2953839275, 6, 2684363008, 32776, 65568, 2684748418, 268959744, 272629760, 2964333130, 285221072, 305135738, 2752512722, 405798986, 1880105474, 5101323394, 9397340296, 19330503178, 36777763336, 69259509898]
def yZ1L : List ℕ := [158141, 108406, 256, 128, 768, 16784, 216719, 2, 4, 8, 8192, 16, 1, 158108, 108342, 253354, 27024, 215695]
def IZ2 : Fin 19 → Fin 37 := ![1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 28, 29, 31]
def JZ2 : Fin 18 → Fin 37 := ![0, 2, 8, 15, 16, 18, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36]
def gZ2L : List ℕ := [6, 32776, 167837712, 65568, 239108161, 35483877760, 142607104, 5595301121, 9856682240, 18446586113, 35534184705, 69893964032, 226983941, 4718592, 231735300, 199229441, 272629760, 34946973697, 3305111552]
def yZ2L : List ℕ := [126381, 32, 208641, 126445, 16391, 1, 4096, 32810, 44074, 109866, 65536, 33322, 207617, 2, 4, 8, 2048, 16]
def sX1L : List ℕ := [124332, 225031, 124396, 166443, 124204, 208641, 1, 225062, 257805, 166699, 91942, 229158, 2048, 249613, 248589, 2, 4, 8, 208657]
def sZ1L : List ℕ := [6906, 1, 128, 2, 4, 7524, 16, 24, 4990, 536, 5022, 6500, 5086, 6780, 14972, 52222, 86274, 19326, 151810]

def getN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def enumOK (N : ℕ → ℕ) (chk : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => chk acc
  | _+1, 0, acc => chk acc
  | k+1, t+1, acc => enumOK N chk k (t+1) acc && enumOK N chk k t (acc ^^^ N k)

def chk7 (Lt : ℕ) (m : ℕ) : Bool := !(decide (pcR 37 (m &&& Lt) % 2 = 1)) || decide (7 ≤ pcR 37 m)

set_option maxRecDepth 100000 in
lemma enumX1 : enumOK (getN gX1L) (chk7 ZbarN) 19 4 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma enumX2 : enumOK (getN gX2L) (chk7 ZbarN) 19 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma enumZ1 : enumOK (getN gZ1L) (chk7 XbarN) 19 3 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma enumZ2 : enumOK (getN gZ2L) (chk7 XbarN) 19 3 0 = true := by decide +kernel


lemma enumOK_sound (N : ℕ → ℕ) (chk : ℕ → Bool) : ∀ (k t acc : ℕ), enumOK N chk k t acc = true →
    ∀ S : Finset ℕ, S ⊆ Finset.range k → S.card ≤ t →
      ∃ m, vecOf m = vecOf acc + ∑ i ∈ S, vecOf (N i) ∧ chk m = true := by
  intro k
  induction k with
  | zero =>
    intro t acc h S hS _
    have : S = ∅ := by
      rw [Finset.range_zero] at hS; exact Finset.subset_empty.mp hS
    subst this
    exact ⟨acc, by simp, by simpa [enumOK] using h⟩
  | succ k ih =>
    intro t acc h S hS hc
    cases t with
    | zero =>
      have : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      subst this
      exact ⟨acc, by simp, by simpa [enumOK] using h⟩
    | succ t =>
      simp only [enumOK, Bool.and_eq_true] at h
      by_cases hk : k ∈ S
      · have hS' : S.erase k ⊆ Finset.range k := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have := hS hx1.2
          rw [Finset.mem_range] at this ⊢
          have : x ≠ k := hx1.1
          omega
        have hc' : (S.erase k).card ≤ t := by
          rw [Finset.card_erase_of_mem hk]; omega
        obtain ⟨m, hm, hchk⟩ := ih t (acc ^^^ N k) h.2 (S.erase k) hS' hc'
        refine ⟨m, ?_, hchk⟩
        rw [hm, vecOf_xor, ← Finset.add_sum_erase S _ hk]
        abel
      · have hS' : S ⊆ Finset.range k := by
          intro x hx
          have := hS hx
          rw [Finset.mem_range] at this ⊢
          have : x ≠ k := fun h => hk (h ▸ hx)
          omega
        exact ih (t+1) acc h.1 S hS' hc

lemma chk7_spec (Lt m : ℕ) (h : chk7 Lt m = true) :
    vecOf m ⬝ᵥ vecOf Lt = 1 → 7 ≤ wt (vecOf m) := by
  intro hd
  rw [dot_vecOf, natCast_zmod2_eq_one] at hd
  rw [wt_vecOf]
  unfold chk7 at h
  rw [decide_eq_true hd] at h
  simpa using h

/-- Enumeration in vector form. -/
lemma enum_vec (gL : List ℕ) (Lt t : ℕ) (h : enumOK (getN gL) (chk7 Lt) 19 t 0 = true)
    (S : Finset (Fin 19)) (hS : S.card ≤ t) :
    (∑ i ∈ S, vecOf (getN gL i)) ⬝ᵥ vecOf Lt = 1 → 7 ≤ wt (∑ i ∈ S, vecOf (getN gL i)) := by
  have hsub : S.map Fin.valEmbedding ⊆ Finset.range 19 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr i.isLt
  obtain ⟨m, hm, hchk⟩ := enumOK_sound (getN gL) (chk7 Lt) 19 t 0 h (S.map Fin.valEmbedding) hsub
    (by rw [Finset.card_map]; exact hS)
  rw [vecOf_zero, zero_add, Finset.sum_map] at hm
  have : (∑ i ∈ S, vecOf (getN gL i)) = vecOf m := by rw [hm]; rfl
  rw [this]
  exact chk7_spec Lt m hchk

lemma mem_perp_iff (Y : Submodule (ZMod 2) V) (v : V) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ y ∈ S, y ⬝ᵥ v = 0 := by
  constructor
  · intro h y hy
    exact h y (Submodule.subset_span hy)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy =>
      show (x + y) ⬝ᵥ v = 0
      rw [add_dotProduct]
      rw [show x ⬝ᵥ v = 0 from hx, show y ⬝ᵥ v = 0 from hy, add_zero]
    | smul a x _ hx =>
      show (a • x) ⬝ᵥ v = 0
      rw [smul_dotProduct, show x ⬝ᵥ v = 0 from hx, smul_zero]

/-- Systematic decomposition on an information set. -/
lemma decomp (Y : Submodule (ZMod 2) V) (I : Fin 19 → Fin 37) (J : Fin 18 → Fin 37)
    (g : Fin 19 → V) (y : Fin 18 → V)
    (hg : ∀ i, g i ∈ perp Y) (hgI : ∀ i i', g i (I i') = if i = i' then 1 else 0)
    (hy : ∀ j, y j ∈ Y) (hyJ : ∀ j j', y j (J j') = if j = j' then 1 else 0)
    (hcov : ∀ l, (∃ i, I i = l) ∨ (∃ j, J j = l))
    (v : V) (hv : v ∈ perp Y) : v = ∑ i, v (I i) • g i := by
  set w := v - ∑ i, v (I i) • g i with hwdef
  have hw : w ∈ perp Y := by
    apply Submodule.sub_mem _ hv
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg i)
  have hwI : ∀ i', w (I i') = 0 := by
    intro i'
    rw [hwdef, Pi.sub_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hgI, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hwJ : ∀ j, w (J j) = 0 := by
    intro j
    have h0 : y j ⬝ᵥ w = 0 := hw (y j) (hy j)
    have h1 : y j ⬝ᵥ w = w (J j) := by
      unfold dotProduct
      rw [Finset.sum_eq_single (J j)]
      · rw [hyJ, if_pos rfl, one_mul]
      · intro l _ hl
        rcases hcov l with ⟨i, rfl⟩ | ⟨j', rfl⟩
        · rw [hwI, mul_zero]
        · have : j ≠ j' := fun h => hl (h ▸ rfl)
          rw [hyJ, if_neg this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h1, h0]
  have hw0 : w = 0 := by
    funext l
    rcases hcov l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hwI i
    · exact hwJ j
  exact (sub_eq_zero.mp hw0)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The parity lemma: `v + (v·Lt) L ∈ X` for `v ∈ perp Y`. -/
lemma parity_mem (X Y : Submodule (ZMod 2) V) (L Lt : V)
    (I : Fin 19 → Fin 37) (J : Fin 18 → Fin 37) (g : Fin 19 → V) (y : Fin 18 → V)
    (hg : ∀ i, g i ∈ perp Y) (hgI : ∀ i i', g i (I i') = if i = i' then 1 else 0)
    (hy : ∀ j, y j ∈ Y) (hyJ : ∀ j j', y j (J j') = if j = j' then 1 else 0)
    (hcov : ∀ l, (∃ i, I i = l) ∨ (∃ j, J j = l))
    (hs : ∀ i, g i + (g i ⬝ᵥ Lt) • L ∈ X)
    (v : V) (hv : v ∈ perp Y) : v + (v ⬝ᵥ Lt) • L ∈ X := by
  have hd := decomp Y I J g y hg hgI hy hyJ hcov v hv
  have : v + (v ⬝ᵥ Lt) • L = ∑ i, v (I i) • (g i + (g i ⬝ᵥ Lt) • L) := by
    conv_lhs => rw [hd]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, Finset.sum_smul, smul_add, ← Finset.sum_add_distrib,
      smul_smul]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i)

/-- Coordinates equal to zero or one. -/
lemma sum_support (v : V) (I : Fin 19 → Fin 37) (g : Fin 19 → V) :
    ∑ i, v (I i) • g i = ∑ i ∈ univ.filter (fun i => v (I i) ≠ 0), g i := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases zmod2_cases (v (I i)) with h | h <;> simp [h]

lemma card_two_sets (v : V) (I1 I2 : Fin 19 → Fin 37) (h1 : Function.Injective I1)
    (h2 : Function.Injective I2) (s : ℕ)
    (hov : (univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l)).card ≤ s) :
    (univ.filter (fun i => v (I1 i) ≠ 0)).card + (univ.filter (fun i => v (I2 i) ≠ 0)).card ≤
      wt v + s := by
  set A := (univ.filter (fun i => v (I1 i) ≠ 0)).image I1
  set B := (univ.filter (fun i => v (I2 i) ≠ 0)).image I2
  have hA : A.card = (univ.filter (fun i => v (I1 i) ≠ 0)).card := Finset.card_image_of_injective _ h1
  have hB : B.card = (univ.filter (fun i => v (I2 i) ≠ 0)).card := Finset.card_image_of_injective _ h2
  have hAB : A ∪ B ⊆ supp v := by
    intro l hl
    unfold supp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hl with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  have hI : A ∩ B ⊆ univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l) := by
    intro l hl
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hl).1
      exact ⟨i, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hl).2
      exact ⟨i, rfl⟩
  have := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_le_card hAB
  have h4 := Finset.card_le_card hI
  unfold wt
  omega

/-- The distance lemma for one side. -/
lemma side_dist (X Y : Submodule (ZMod 2) V) (L Lt : V)
    (I1 : Fin 19 → Fin 37) (J1 : Fin 18 → Fin 37) (g1 : Fin 19 → V) (y1 : Fin 18 → V)
    (hg1 : ∀ i, g1 i ∈ perp Y) (hgI1 : ∀ i i', g1 i (I1 i') = if i = i' then 1 else 0)
    (hy1 : ∀ j, y1 j ∈ Y) (hyJ1 : ∀ j j', y1 j (J1 j') = if j = j' then 1 else 0)
    (hcov1 : ∀ l, (∃ i, I1 i = l) ∨ (∃ j, J1 j = l))
    (hs : ∀ i, g1 i + (g1 i ⬝ᵥ Lt) • L ∈ X)
    (I2 : Fin 19 → Fin 37) (J2 : Fin 18 → Fin 37) (g2 : Fin 19 → V) (y2 : Fin 18 → V)
    (hg2 : ∀ i, g2 i ∈ perp Y) (hgI2 : ∀ i i', g2 i (I2 i') = if i = i' then 1 else 0)
    (hy2 : ∀ j, y2 j ∈ Y) (hyJ2 : ∀ j j', y2 j (J2 j') = if j = j' then 1 else 0)
    (hcov2 : ∀ l, (∃ i, I2 i = l) ∨ (∃ j, J2 j = l))
    (hinj1 : Function.Injective I1) (hinj2 : Function.Injective I2) (s t1 t2 : ℕ)
    (hov : (univ.filter fun l => (∃ i, I1 i = l) ∧ (∃ i, I2 i = l)).card ≤ s)
    (hst : 6 + s < (t1 + 1) + (t2 + 1))
    (hen1 : ∀ S : Finset (Fin 19), S.card ≤ t1 → (∑ i ∈ S, g1 i) ⬝ᵥ Lt = 1 →
      7 ≤ wt (∑ i ∈ S, g1 i))
    (hen2 : ∀ S : Finset (Fin 19), S.card ≤ t2 → (∑ i ∈ S, g2 i) ⬝ᵥ Lt = 1 →
      7 ≤ wt (∑ i ∈ S, g2 i))
    (v : V) (hv : v ∈ perp Y) (hvX : v ∉ X) : 7 ≤ wt v := by
  have hpar : v ⬝ᵥ Lt = 1 := by
    rcases zmod2_cases (v ⬝ᵥ Lt) with h | h
    · exfalso; apply hvX
      have := parity_mem X Y L Lt I1 J1 g1 y1 hg1 hgI1 hy1 hyJ1 hcov1 hs v hv
      rwa [h, zero_smul, add_zero] at this
    · exact h
  by_contra hlt
  push Not at hlt
  have hc := card_two_sets v I1 I2 hinj1 hinj2 s hov
  by_cases hc1 : (univ.filter (fun i => v (I1 i) ≠ 0)).card ≤ t1
  · have hd := decomp Y I1 J1 g1 y1 hg1 hgI1 hy1 hyJ1 hcov1 v hv
    rw [sum_support] at hd
    have := hen1 _ hc1 (by rw [← hd]; exact hpar)
    rw [← hd] at this; omega
  · have hc2 : (univ.filter (fun i => v (I2 i) ≠ 0)).card ≤ t2 := by omega
    have hd := decomp Y I2 J2 g2 y2 hg2 hgI2 hy2 hyJ2 hcov2 v hv
    rw [sum_support] at hd
    have := hen2 _ hc2 (by rw [← hd]; exact hpar)
    rw [← hd] at this; omega

def xorSel (N : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => xorSel N κ k ^^^ (if κ.testBit k then N k else 0)

lemma xorSel_mem (N : ℕ → ℕ) (κ : ℕ) (Y : Submodule (ZMod 2) V) (K : ℕ)
    (hN : ∀ k < K, vecOf (N k) ∈ Y) : ∀ k ≤ K, vecOf (xorSel N κ k) ∈ Y := by
  intro k
  induction k with
  | zero => intro _; rw [xorSel, vecOf_zero]; exact Y.zero_mem
  | succ k ih =>
    intro hk
    rw [xorSel, vecOf_xor]
    apply Y.add_mem (ih (by omega))
    split_ifs
    · exact hN k (by omega)
    · rw [vecOf_zero]; exact Y.zero_mem

lemma smul_vecOf (a Lt L : ℕ) :
    (vecOf a ⬝ᵥ vecOf Lt) • vecOf L = vecOf (if pcR 37 (a &&& Lt) % 2 = 1 then L else 0) := by
  rw [dot_vecOf]
  split_ifs with h
  · rw [(natCast_zmod2_eq_one _).mpr h, one_smul]
  · have h0 : ((pcR 37 (a &&& Lt) : ℕ) : ZMod 2) = 0 := by
      rcases zmod2_cases ((pcR 37 (a &&& Lt) : ℕ) : ZMod 2) with h' | h'
      · exact h'
      · exact absurd ((natCast_zmod2_eq_one _).mp h') h
    rw [h0, zero_smul, vecOf_zero]

lemma dot_zero_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 0) : vecOf a ⬝ᵥ vecOf b = 0 := by
  rw [dot_vecOf, ← ZMod.natCast_mod, h]; rfl

lemma dot_one_of (a b : ℕ) (h : pcR 37 (a &&& b) % 2 = 1) : vecOf a ⬝ᵥ vecOf b = 1 := by
  rw [dot_vecOf, natCast_zmod2_eq_one]; exact h

def xc (k : Fin 18) : V := vecOf (getN XL k)
def zc (k : Fin 18) : V := vecOf (getN ZL k)

lemma xlist : q37XChecks.map lab = List.ofFn xc := by decide +kernel
lemma zlist : q37ZChecks.map lab = List.ofFn zc := by decide +kernel

lemma SX_eq : q37.SX = Submodule.span (ZMod 2) (Set.range xc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37XChecks.map lab} = _
  rw [xlist]
  congr 1
  ext v
  exact List.mem_ofFn' xc v

lemma SZ_eq : q37.SZ = Submodule.span (ZMod 2) (Set.range zc) := by
  show Submodule.span (ZMod 2) {v | v ∈ q37ZChecks.map lab} = _
  rw [zlist]
  congr 1
  ext v
  exact List.mem_ofFn' zc v

lemma Xbar_eq : q37Xbar = vecOf XbarN := by decide +kernel
lemma Zbar_eq : q37Zbar = vecOf ZbarN := by decide +kernel

lemma mem_perp_SZ (v : V) : v ∈ perp q37.SZ ↔ ∀ k, zc k ⬝ᵥ v = 0 := by
  rw [SZ_eq, mem_perp_span]
  simp

lemma mem_perp_SX (v : V) : v ∈ perp q37.SX ↔ ∀ k, xc k ⬝ᵥ v = 0 := by
  rw [SX_eq, mem_perp_span]
  simp

lemma xc_mem (k : Fin 18) : xc k ∈ q37.SX := by
  rw [SX_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma zc_mem (k : Fin 18) : zc k ∈ q37.SZ := by
  rw [SZ_eq]; exact Submodule.subset_span ⟨k, rfl⟩

lemma valid_nat : ∀ k k' : Fin 18, pcR 37 (getN ZL k &&& getN XL k') % 2 = 0 := by decide +kernel

lemma q37_valid : q37.IsValid := by
  unfold CSSCode.IsValid
  rw [SX_eq, Submodule.span_le]
  rintro _ ⟨k', rfl⟩
  rw [SetLike.mem_coe, mem_perp_SZ]
  intro k
  exact dot_zero_of _ _ (valid_nat k k')

lemma Xbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN ZL k &&& XbarN) % 2 = 0 := by decide +kernel
lemma Zbar_perp_nat : ∀ k : Fin 18, pcR 37 (getN XL k &&& ZbarN) % 2 = 0 := by decide +kernel
lemma XZ_nat : pcR 37 (XbarN &&& ZbarN) % 2 = 1 := by decide +kernel

lemma Xbar_perp : q37Xbar ∈ perp q37.SZ := by
  rw [mem_perp_SZ, Xbar_eq]; intro k; exact dot_zero_of _ _ (Xbar_perp_nat k)

lemma Zbar_perp : q37Zbar ∈ perp q37.SX := by
  rw [mem_perp_SX, Zbar_eq]; intro k; exact dot_zero_of _ _ (Zbar_perp_nat k)

lemma XZ_dot : q37Xbar ⬝ᵥ q37Zbar = 1 := by
  rw [Xbar_eq, Zbar_eq]; exact dot_one_of _ _ XZ_nat

lemma xN_mem : ∀ k < 18, vecOf (getN XL k) ∈ q37.SX := fun k hk => xc_mem ⟨k, hk⟩
lemma zN_mem : ∀ k < 18, vecOf (getN ZL k) ∈ q37.SZ := fun k hk => zc_mem ⟨k, hk⟩

/-! X side data checks -/
lemma gX1_perp : ∀ (i : Fin 19) (k : Fin 18), pcR 37 (getN ZL k &&& getN gX1L i) % 2 = 0 := by
  decide +kernel
lemma gX2_perp : ∀ (i : Fin 19) (k : Fin 18), pcR 37 (getN ZL k &&& getN gX2L i) % 2 = 0 := by
  decide +kernel
lemma gX1_I : ∀ i i' : Fin 19, vecOf (getN gX1L i) (IX1 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma gX2_I : ∀ i i' : Fin 19, vecOf (getN gX2L i) (IX2 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma yX1_J : ∀ j j' : Fin 18,
    vecOf (xorSel (getN ZL) (getN yX1L j) 18) (JX1 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma yX2_J : ∀ j j' : Fin 18,
    vecOf (xorSel (getN ZL) (getN yX2L j) 18) (JX2 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma covX1 : ∀ l, (∃ i, IX1 i = l) ∨ (∃ j, JX1 j = l) := by decide +kernel
lemma covX2 : ∀ l, (∃ i, IX2 i = l) ∨ (∃ j, JX2 j = l) := by decide +kernel
lemma injX1 : Function.Injective IX1 := by decide +kernel
lemma injX2 : Function.Injective IX2 := by decide +kernel
lemma ovX : (univ.filter fun l => (∃ i, IX1 i = l) ∧ (∃ i, IX2 i = l)).card ≤ 2 := by decide +kernel
lemma sX1_nat : ∀ i : Fin 19, getN gX1L i ^^^
    (if pcR 37 (getN gX1L i &&& ZbarN) % 2 = 1 then XbarN else 0) =
      xorSel (getN XL) (getN sX1L i) 18 := by decide +kernel

/-! Z side data checks -/
lemma gZ1_perp : ∀ (i : Fin 19) (k : Fin 18), pcR 37 (getN XL k &&& getN gZ1L i) % 2 = 0 := by
  decide +kernel
lemma gZ2_perp : ∀ (i : Fin 19) (k : Fin 18), pcR 37 (getN XL k &&& getN gZ2L i) % 2 = 0 := by
  decide +kernel
lemma gZ1_I : ∀ i i' : Fin 19, vecOf (getN gZ1L i) (IZ1 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma gZ2_I : ∀ i i' : Fin 19, vecOf (getN gZ2L i) (IZ2 i') = if i = i' then 1 else 0 := by
  decide +kernel
lemma yZ1_J : ∀ j j' : Fin 18,
    vecOf (xorSel (getN XL) (getN yZ1L j) 18) (JZ1 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma yZ2_J : ∀ j j' : Fin 18,
    vecOf (xorSel (getN XL) (getN yZ2L j) 18) (JZ2 j') = if j = j' then 1 else 0 := by
  decide +kernel
lemma covZ1 : ∀ l, (∃ i, IZ1 i = l) ∨ (∃ j, JZ1 j = l) := by decide +kernel
lemma covZ2 : ∀ l, (∃ i, IZ2 i = l) ∨ (∃ j, JZ2 j = l) := by decide +kernel
lemma injZ1 : Function.Injective IZ1 := by decide +kernel
lemma injZ2 : Function.Injective IZ2 := by decide +kernel
lemma ovZ : (univ.filter fun l => (∃ i, IZ1 i = l) ∧ (∃ i, IZ2 i = l)).card ≤ 1 := by decide +kernel
lemma sZ1_nat : ∀ i : Fin 19, getN gZ1L i ^^^
    (if pcR 37 (getN gZ1L i &&& XbarN) % 2 = 1 then ZbarN else 0) =
      xorSel (getN ZL) (getN sZ1L i) 18 := by decide +kernel

lemma perpSZ_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN ZL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SZ := by
  rw [mem_perp_SZ]; intro k; exact dot_zero_of _ _ (h k)

lemma perpSX_of (a : ℕ) (h : ∀ k : Fin 18, pcR 37 (getN XL k &&& a) % 2 = 0) :
    vecOf a ∈ perp q37.SX := by
  rw [mem_perp_SX]; intro k; exact dot_zero_of _ _ (h k)

theorem distX : ∀ v ∈ perp q37.SZ, v ∉ q37.SX → 7 ≤ wt v := by
  intro v hv hvX
  refine side_dist q37.SX q37.SZ q37Xbar q37Zbar
    IX1 JX1 (fun i => vecOf (getN gX1L i)) (fun j => vecOf (xorSel (getN ZL) (getN yX1L j) 18))
    (fun i => perpSZ_of _ (gX1_perp i)) gX1_I
    (fun j => xorSel_mem _ _ _ 18 zN_mem 18 le_rfl) yX1_J covX1 ?_
    IX2 JX2 (fun i => vecOf (getN gX2L i)) (fun j => vecOf (xorSel (getN ZL) (getN yX2L j) 18))
    (fun i => perpSZ_of _ (gX2_perp i)) gX2_I
    (fun j => xorSel_mem _ _ _ 18 zN_mem 18 le_rfl) yX2_J covX2
    injX1 injX2 2 4 3 ovX (by norm_num) ?_ ?_ v hv hvX
  · intro i
    rw [Xbar_eq, Zbar_eq, smul_vecOf, ← vecOf_xor, sX1_nat]
    exact xorSel_mem _ _ _ 18 xN_mem 18 le_rfl
  · intro S hS
    rw [Zbar_eq]; exact enum_vec gX1L ZbarN 4 enumX1 S hS
  · intro S hS
    rw [Zbar_eq]; exact enum_vec gX2L ZbarN 3 enumX2 S hS

theorem distZ : ∀ v ∈ perp q37.SX, v ∉ q37.SZ → 7 ≤ wt v := by
  intro v hv hvZ
  refine side_dist q37.SZ q37.SX q37Zbar q37Xbar
    IZ1 JZ1 (fun i => vecOf (getN gZ1L i)) (fun j => vecOf (xorSel (getN XL) (getN yZ1L j) 18))
    (fun i => perpSX_of _ (gZ1_perp i)) gZ1_I
    (fun j => xorSel_mem _ _ _ 18 xN_mem 18 le_rfl) yZ1_J covZ1 ?_
    IZ2 JZ2 (fun i => vecOf (getN gZ2L i)) (fun j => vecOf (xorSel (getN XL) (getN yZ2L j) 18))
    (fun i => perpSX_of _ (gZ2_perp i)) gZ2_I
    (fun j => xorSel_mem _ _ _ 18 xN_mem 18 le_rfl) yZ2_J covZ2
    injZ1 injZ2 1 3 3 ovZ (by norm_num) ?_ ?_ v hv hvZ
  · intro i
    rw [Xbar_eq, Zbar_eq, smul_vecOf, ← vecOf_xor, sZ1_nat]
    exact xorSel_mem _ _ _ 18 zN_mem 18 le_rfl
  · intro S hS
    rw [Xbar_eq]; exact enum_vec gZ1L XbarN 3 enumZ1 S hS
  · intro S hS
    rw [Xbar_eq]; exact enum_vec gZ2L XbarN 3 enumZ2 S hS

lemma Xbar_notin : q37Xbar ∉ q37.SX := by
  intro h
  have : q37Xbar ⬝ᵥ q37Zbar = 0 := (mem_perp_iff _ _).mp Zbar_perp q37Xbar h
  rw [XZ_dot] at this
  exact absurd this (by decide)

lemma Zbar_notin : q37Zbar ∉ q37.SZ := by
  intro h
  have : q37Zbar ⬝ᵥ q37Xbar = 0 := (mem_perp_iff _ _).mp Xbar_perp q37Zbar h
  rw [dotProduct_comm, XZ_dot] at this
  exact absurd this (by decide)

lemma Xbar_LX : q37Xbar ∈ q37.LX := ⟨Xbar_perp, Xbar_notin⟩
lemma Zbar_LZ : q37Zbar ∈ q37.LZ := ⟨Zbar_perp, Zbar_notin⟩

lemma wt_Xbar : wt q37Xbar = 7 := by decide +kernel
lemma wt_Zbar : wt q37Zbar = 7 := by decide +kernel

/-- `parity_mem` for the X side, specialised. -/
lemma parX (v : V) (hv : v ∈ perp q37.SZ) : v + (v ⬝ᵥ q37Zbar) • q37Xbar ∈ q37.SX := by
  refine parity_mem q37.SX q37.SZ q37Xbar q37Zbar
    IX1 JX1 (fun i => vecOf (getN gX1L i)) (fun j => vecOf (xorSel (getN ZL) (getN yX1L j) 18))
    (fun i => perpSZ_of _ (gX1_perp i)) gX1_I
    (fun j => xorSel_mem _ _ _ 18 zN_mem 18 le_rfl) yX1_J covX1 ?_ v hv
  intro i
  rw [Xbar_eq, Zbar_eq, smul_vecOf, ← vecOf_xor, sX1_nat]
  exact xorSel_mem _ _ _ 18 xN_mem 18 le_rfl

lemma perpSZ_eq : perp q37.SZ = q37.SX ⊔ Submodule.span (ZMod 2) {q37Xbar} := by
  apply le_antisymm
  · intro v hv
    have h := parX v hv
    have : v = (v + (v ⬝ᵥ q37Zbar) • q37Xbar) + (v ⬝ᵥ q37Zbar) • q37Xbar := by
      rw [add_assoc, ← add_smul]
      have : (v ⬝ᵥ q37Zbar) + (v ⬝ᵥ q37Zbar) = 0 := by
        rcases zmod2_cases (v ⬝ᵥ q37Zbar) with h' | h' <;> rw [h'] <;> decide
      rw [this, zero_smul, add_zero]
    rw [this]
    exact Submodule.add_mem_sup h (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · apply sup_le q37_valid
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Xbar_perp

lemma numLogical_eq : q37.numLogical = 1 := by
  unfold CSSCode.numLogical
  rw [perpSZ_eq]
  have hinf : q37.SX ⊓ Submodule.span (ZMod 2) {q37Xbar} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_singleton] at hx
    obtain ⟨hx1, c, rfl⟩ := hx
    rw [Submodule.mem_bot]
    rcases zmod2_cases c with h | h
    · rw [h, zero_smul]
    · rw [h, one_smul] at hx1; exact absurd hx1 Xbar_notin
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq q37.SX (Submodule.span (ZMod 2) {q37Xbar})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton] at h1
  · omega
  · intro h; apply Xbar_notin; rw [h]; exact q37.SX.zero_mem

lemma dX_eq : q37.dX = 7 := by
  apply le_antisymm
  · calc q37.dX ≤ (wt q37Xbar : ℕ∞) := iInf₂_le q37Xbar Xbar_LX
      _ = 7 := by rw [wt_Xbar]; rfl
  · apply le_iInf₂
    intro v hv
    have := distX v hv.1 hv.2
    exact_mod_cast this

lemma dZ_eq : q37.dZ = 7 := by
  apply le_antisymm
  · calc q37.dZ ≤ (wt q37Zbar : ℕ∞) := iInf₂_le q37Zbar Zbar_LZ
      _ = 7 := by rw [wt_Zbar]; rfl
  · apply le_iInf₂
    intro v hv
    have := distZ v hv.1 hv.2
    exact_mod_cast this

lemma supp_sub_left (a b : V) : supp a ⊆ pauliSupp a b := by
  intro i hi
  unfold supp at hi; unfold pauliSupp
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, Or.inl hi.2⟩

lemma supp_sub_right (a b : V) : supp b ⊆ pauliSupp a b := by
  intro i hi
  unfold supp at hi; unfold pauliSupp
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, Or.inr hi.2⟩

/-- Every nontrivial logical has support of size at least seven. -/
lemma nontriv_ge (a b : V) (h : q37.IsNontrivialLogical a b) : 7 ≤ (pauliSupp a b).card := by
  obtain ⟨ha, hb, hn⟩ := h
  by_cases haX : a ∈ q37.SX
  · have hbZ : b ∉ q37.SZ := fun hbZ => hn ⟨haX, hbZ⟩
    have := distZ b hb hbZ
    exact this.trans (Finset.card_le_card (supp_sub_right a b))
  · have := distX a ha haX
    exact this.trans (Finset.card_le_card (supp_sub_left a b))

lemma partsMet_id (s : Finset (Fin 37)) : CSSCode.partsMet id s = s.card := by
  unfold CSSCode.partsMet; rw [Finset.image_id]

lemma pauliSupp_Xbar : (pauliSupp q37Xbar 0).card = 7 := by decide +kernel

lemma mixedDist_eq : q37.mixedDist = 7 := by
  unfold CSSCode.mixedDist CSSCode.partDist
  apply le_antisymm
  · have hmem : (q37Xbar, (0 : V)) ∈ {p : BVec (Fin 37) × BVec (Fin 37) |
        q37.IsNontrivialLogical p.1 p.2} := by
      refine ⟨Xbar_perp, Submodule.zero_mem _, ?_⟩
      intro h; exact Xbar_notin h.1
    calc _ ≤ ((CSSCode.partsMet id (pauliSupp q37Xbar 0) : ℕ) : ℕ∞) := iInf₂_le _ hmem
      _ = 7 := by rw [partsMet_id, pauliSupp_Xbar]; rfl
  · apply le_iInf₂
    intro p hp
    rw [partsMet_id]
    have := nontriv_ge p.1 p.2 hp
    exact_mod_cast this

end Q37Aux

open Q37Aux in
theorem solution :
    q37.IsValid ∧ q37.numLogical = 1 ∧ q37.dX = 7 ∧ q37.dZ = 7 ∧ q37.dist = 7 ∧
    q37.mixedDist = 7 ∧
    q37Xbar ∈ q37.LX ∧ q37Zbar ∈ q37.LZ ∧ wt q37Xbar = 7 ∧ wt q37Zbar = 7 ∧
    q37Xbar ⬝ᵥ q37Zbar = 1 := by
  refine ⟨q37_valid, numLogical_eq, dX_eq, dZ_eq, ?_, mixedDist_eq, Xbar_LX, Zbar_LZ, wt_Xbar,
    wt_Zbar, XZ_dot⟩
  unfold CSSCode.dist
  rw [dX_eq, dZ_eq, min_self]
