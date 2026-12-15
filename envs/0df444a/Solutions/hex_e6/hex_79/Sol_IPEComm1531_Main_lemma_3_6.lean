-- Prove2me | solution 1 for IPEComm1531.Main.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:58:08.563911+00:00
-- url     : https://prove2.me/submissions/2b2f18d7-5ffb-4df6-8f72-79c03ed83b35

import Mathlib
import Definitions.hex_2e.hex_ef.Def_IPEComm1531_Main_Construction

open IPEComm1531.Main
open Classical

namespace L36

noncomputable def zeros {m : ℕ} (f : Fin m → F) : ℕ := (Finset.univ.filter fun i => f i = 0).card

lemma radius_eq (j : ℕ) : radius j = 512 * slack j := by
  unfold slack radius
  rw [show 12 * j + 22 = 9 + (12 * j + 13) by ring, pow_add]
  norm_num

lemma slack_pos (j : ℕ) : 1 ≤ slack j := by
  unfold slack radius
  rw [show 12 * j + 22 = 9 + (12 * j + 13) by ring, pow_add]
  norm_num; exact Nat.one_le_two_pow

lemma weight_le {n : ℕ} (x : Bits n) : weight x ≤ n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bit_ne_zero (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

lemma card_ind {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ i, if P i then 1 else 0 := by
  rw [Finset.card_filter]

/-- `dist + 2|x∧z| = |x| + |z|` and `dist + |x|+|z| = 2|x∨z|`. -/
lemma ident {n : ℕ} (x z : Bits n) :
    distance x z + 2 * (Finset.univ.filter fun i => x i = 1 ∧ z i = 1).card = weight x + weight z ∧
    distance x z + weight x + weight z = 2 * (Finset.univ.filter fun i => x i = 1 ∨ z i = 1).card := by
  unfold distance weight
  simp only [card_ind, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor <;>
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    have key : ∀ a b : ZMod 2, ((if a + b ≠ 0 then 1 else 0) + 2 * if a = 1 ∧ b = 1 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) ∧
      (((if a + b ≠ 0 then 1 else 0) + if a ≠ 0 then 1 else 0) + if b ≠ 0 then 1 else 0) =
      2 * (if a = 1 ∨ b = 1 then 1 else 0 : ℕ) := by decide
    first | exact (key (x i) (z i)).1 | exact (key (x i) (z i)).2

lemma zeros_mul_le {m : ℕ} (f g : Fin m → F) : zeros (f * g) ≤ zeros f + zeros g := by
  unfold zeros
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.mul_apply]
  exact mul_eq_zero.mp

lemma mul_ne_zero_of {m : ℕ} (f g : Fin m → F) (h : zeros f + zeros g < m) : f * g ≠ 0 := by
  intro h0
  have := zeros_mul_le f g
  rw [h0] at this
  unfold zeros at this h
  have e : (Finset.univ.filter fun i : Fin m => (0 : Fin m → F) i = 0) = Finset.univ := by
    ext; simp
  rw [e, Finset.card_univ, Fintype.card_fin] at this
  omega

lemma inRange_iff (j b : ℕ) : InRange j b ↔ slack j ≤ b ∧ b ≤ 2 * radius j := Iff.rfl

section
variable (S : Spaces) (hS : S.Good)
include hS

lemma mono {j b c : ℕ} (hb : InRange j b) (hc : InRange j c) (h : b ≤ c) {f}
    (hf : f ∈ S.space j b) : f ∈ S.space j c := hS.2.1 j b c hb hc h hf

lemma roots {j b : ℕ} (hb : InRange j b) {f} (hf : f ∈ S.space j b) (h0 : f ≠ 0) :
    zeros f ≤ b := hS.2.2.2 j b hb f hf h0

lemma mulmem {j b c : ℕ} (hb : InRange j b) (hc : InRange j c) (h : b + c ≤ 2 * radius j) {f g}
    (hf : f ∈ S.space j b) (hg : g ∈ S.space j c) : f * g ∈ S.space j (b + c) :=
  hS.2.2.1 j b c hb hc h f hf g hg
end

lemma comb_mem (S : Spaces) (j b : ℕ) (α : Fin (S.size j b) → F) :
    (∑ a, α a • S.row j b a) ∈ S.space j b :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma certA_mem (S : Spaces) (j : ℕ) (c : Bits (certificateLength S j)) :
    certA S j c ∈ S.space j (3 * slack j) := comb_mem S j _ _

lemma certB_mem (S : Spaces) (j : ℕ) (c : Bits (certificateLength S j)) :
    certB S j c ∈ S.space j (3 * slack j) := comb_mem S j _ _


lemma vanish_card (S : Spaces) (p : Prescribed) (hp : PrescribedCorrect S p) (j : ℕ)
    (x z : Bits (radius j)) (g : Fin (2 * radius j) → F)
    (hg : ∀ i : Fin (radius j), x i = 1 ∨ z i = 1 → g (Fin.castLE (by omega) i) = 0) :
    (Finset.univ.filter fun i => x i = 1 ∨ z i = 1).card ≤ zeros g := by
  unfold zeros
  refine Finset.card_le_card_of_injOn (Fin.castLE (by omega)) ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    exact hg i hi
  · intro a _ b _ hab
    exact Fin.castLE_injective _ hab

lemma part3 (S : Spaces) (p : Prescribed) (hS : S.Good) (hp : PrescribedCorrect S p)
    (j : ℕ) (x z : Bits (radius j)) (c : Bits (certificateLength S j))
    (hne : p j x * certA S j c - p j z * certB S j c ≠ 0) :
    ((Finset.univ.filter fun i : Fin (2 * radius j) =>
          p j x i * certA S j c i = p j z i * certB S j c i).card : ℝ) /
        (2 * radius j : ℝ) < 3 / 5 := by
  have hr := radius_eq j
  have hδ := slack_pos j
  have wx := weight_le x
  have wz := weight_le z
  have hRM : InRange j (max (weight x) (weight z) + slack j) := by rw [inRange_iff]; omega
  have h3 : InRange j (3 * slack j) := by rw [inRange_iff]; omega
  have hRM3 : InRange j (max (weight x) (weight z) + slack j + 3 * slack j) := by
    rw [inRange_iff]; omega
  have hx : p j x ∈ S.space j (max (weight x) (weight z) + slack j) :=
    mono S hS (b := weight x + slack j) (by rw [inRange_iff]; omega) hRM (by omega) (hp j x).1
  have hz : p j z ∈ S.space j (max (weight x) (weight z) + slack j) :=
    mono S hS (b := weight z + slack j) (by rw [inRange_iff]; omega) hRM (by omega) (hp j z).1
  have hD := Submodule.sub_mem _ (mulmem S hS hRM h3 (by omega) hx (certA_mem S j c))
    (mulmem S hS hRM h3 (by omega) hz (certB_mem S j c))
  have hz0 := roots S hS hRM3 hD hne
  have e : (Finset.univ.filter fun i : Fin (2 * radius j) =>
          p j x i * certA S j c i = p j z i * certB S j c i) =
      Finset.univ.filter fun i => (p j x * certA S j c - p j z * certB S j c) i = 0 := by
    ext i; simp [sub_eq_zero]
  rw [e]
  have hc : zeros (p j x * certA S j c - p j z * certB S j c) ≤ 516 * slack j := by omega
  unfold zeros at hc
  have hrR : (radius j : ℝ) = 512 * (slack j : ℝ) := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ slack j := by exact_mod_cast hδ
  have hpos : (0 : ℝ) < 2 * radius j := by rw [hrR]; linarith
  rw [div_lt_iff₀ hpos]
  have : ((Finset.univ.filter fun i => (p j x * certA S j c - p j z * certB S j c) i = 0).card : ℝ)
      ≤ 516 * slack j := by exact_mod_cast hc
  rw [hrR]
  linarith

lemma part2 (S : Spaces) (p : Prescribed) (hS : S.Good) (hp : PrescribedCorrect S p)
    (j : ℕ) (x z : Bits (radius j)) (c : Bits (certificateLength S j))
    (h : Check S p j x z c) : distance x z ≤ 8 * slack j := by
  obtain ⟨hA, hEq⟩ := h
  have hr := radius_eq j
  have hδ := slack_pos j
  have wx := weight_le x
  have wz := weight_le z
  have h3 : InRange j (3 * slack j) := by rw [inRange_iff]; omega
  have hRx : InRange j (weight x + slack j) := by rw [inRange_iff]; omega
  have hRz : InRange j (weight z + slack j) := by rw [inRange_iff]; omega
  have gx := mulmem S hS hRx h3 (by omega) (hp j x).1 (certA_mem S j c)
  have gz := mulmem S hS hRz h3 (by omega) (hp j z).1 (certB_mem S j c)
  have zpx := roots S hS hRx (hp j x).1 (hp j x).2.1
  have zA := roots S hS h3 (certA_mem S j c) hA
  have gne : p j x * certA S j c ≠ 0 := mul_ne_zero_of _ _ (by omega)
  have zx := roots S hS (by rw [inRange_iff]; omega) gx gne
  rw [hEq] at gne
  have zz := roots S hS (by rw [inRange_iff]; omega) gz gne
  rw [← hEq] at zz
  have hv := vanish_card S p hp j x z (p j x * certA S j c) (by
    intro i hi
    rcases hi with hi | hi
    · simp [(hp j x).2.2 i hi]
    · rw [hEq]; simp [(hp j z).2.2 i hi])
  have := ident x z
  omega


lemma decode_repr (t : F) : decodeField (fun i => fieldBasis.repr t i) = t := by
  unfold decodeField
  exact fieldBasis.sum_repr t

lemma part1 (S : Spaces) (p : Prescribed) (hS : S.Good) (hp : PrescribedCorrect S p)
    (j : ℕ) (x z : Bits (radius j)) (hd : distance x z ≤ slack j) :
    ∃ c : Bits (certificateLength S j), Check S p j x z c := by
  have hr := radius_eq j
  have hδ := slack_pos j
  have wx := weight_le x
  have wz := weight_le z
  have h3 : InRange j (3 * slack j) := by rw [inRange_iff]; omega
  have hRx : InRange j (weight x + slack j) := by rw [inRange_iff]; omega
  have hRz : InRange j (weight z + slack j) := by rw [inRange_iff]; omega
  obtain ⟨hli, hsz, -⟩ := hS.1 j (3 * slack j) h3
  have hsize : 5 * slack j + 2 ≤ 2 * S.size j (3 * slack j) := by
    have : ((5 * slack j + 2 : ℕ) : ℝ) ≤ ((2 * S.size j (3 * slack j) : ℕ) : ℝ) := by
      push_cast at hsz ⊢; linarith
    exact_mod_cast this
  have zpx := roots S hS hRx (hp j x).1 (hp j x).2.1
  have zpz := roots S hS hRz (hp j z).1 (hp j z).2.1
  set A0 := Finset.univ.filter fun i : Fin (2 * radius j) => p j x i = 0 ∧ p j z i = 0 with hA0def
  have hA0 : (Finset.univ.filter fun i => x i = 1 ∧ z i = 1).card ≤ A0.card := by
    refine Finset.card_le_card_of_injOn (Fin.castLE (by omega)) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hA0def] at hi ⊢
      exact ⟨(hp j x).2.2 i hi.1, (hp j z).2.2 i hi.2⟩
    · intro a _ b _ hab
      exact Fin.castLE_injective _ hab
  have hA0' : A0.card ≤ weight x + slack j := by
    refine le_trans (Finset.card_le_card ?_) zpx
    intro i; simp only [hA0def, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => h.1
  have hcomp : 5 * slack j + 1 ≤ A0ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcomp
  set h := S.size j (3 * slack j) with hh
  set f := S.row j (3 * slack j) with hf
  let L : ((Fin h → F) × (Fin h → F)) →ₗ[F] (T → F) :=
    { toFun := fun v t => p j x t * (∑ a, v.1 a * f a t) - p j z t * (∑ a, v.2 a * f a t)
      map_add' := by
        intro v w; funext t
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro m v; funext t
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum]
        ring }
  have hrank : Module.finrank F (T → F) < Module.finrank F ((Fin h → F) × (Fin h → F)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_fin, hTc]
    omega
  have hker := L.ker_ne_bot_of_finrank_lt hrank
  obtain ⟨v, hvk, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hvk
  set a : Fin (2 * radius j) → F := ∑ i, v.1 i • f i with ha
  set b : Fin (2 * radius j) → F := ∑ i, v.2 i • f i with hb
  have hapt : ∀ t, a t = ∑ i, v.1 i * f i t := by
    intro t; simp [ha, Finset.sum_apply]
  have hbpt : ∀ t, b t = ∑ i, v.2 i * f i t := by
    intro t; simp [hb, Finset.sum_apply]
  have haM : a ∈ S.space j (3 * slack j) := comb_mem S j _ v.1
  have hbM : b ∈ S.space j (3 * slack j) := comb_mem S j _ v.2
  have hRM : InRange j (max (weight x) (weight z) + slack j) := by rw [inRange_iff]; omega
  have hRM3 : InRange j (max (weight x) (weight z) + slack j + 3 * slack j) := by
    rw [inRange_iff]; omega
  have hx : p j x ∈ S.space j (max (weight x) (weight z) + slack j) :=
    mono S hS hRx hRM (by omega) (hp j x).1
  have hz : p j z ∈ S.space j (max (weight x) (weight z) + slack j) :=
    mono S hS hRz hRM (by omega) (hp j z).1
  have hD := Submodule.sub_mem _ (mulmem S hS hRM h3 (by omega) hx haM)
    (mulmem S hS hRM h3 (by omega) hz hbM)
  have hD0 : p j x * a - p j z * b = 0 := by
    by_contra hne
    have := roots S hS hRM3 hD hne
    have hsub : A0 ∪ T ⊆ Finset.univ.filter fun i => (p j x * a - p j z * b) i = 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.mul_apply]
      rcases Finset.mem_union.mp hi with hi | hi
      · simp only [hA0def, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi.1, hi.2]
      · have := congrFun hvk ⟨i, hi⟩
        simpa [L, hapt, hbpt] using this
    have hdisj : Disjoint A0 T := by
      rw [Finset.disjoint_iff_ne]
      intro u hu w hw huw
      subst huw
      have := hT hw
      simp [hu] at this
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have := ident x z
    have m1 := le_max_left (weight x) (weight z)
    have m2 := le_max_right (weight x) (weight z)
    have m3 := max_choice (weight x) (weight z)
    have i1 : (Finset.univ.filter fun i => x i = 1 ∧ z i = 1).card ≤ weight x := by
      unfold weight; apply Finset.card_le_card; intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro h; rw [h.1]; decide
    have i2 : (Finset.univ.filter fun i => x i = 1 ∧ z i = 1).card ≤ weight z := by
      unfold weight; apply Finset.card_le_card; intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro h; rw [h.2]; decide
    unfold zeros at *
    rcases m3 with m3 | m3 <;> omega
  have hA : a ≠ 0 := by
    intro ha0
    have hv1 : v.1 = 0 := by
      funext i
      exact Fintype.linearIndependent_iff.mp hli v.1 (by rw [← ha0]) i
    have hv2 : v.2 ≠ 0 := by
      intro hv2; exact hv0 (Prod.ext hv1 hv2)
    have hb0 : b ≠ 0 := by
      intro hb0
      apply hv2
      funext i
      exact Fintype.linearIndependent_iff.mp hli v.2 (by rw [← hb0]) i
    have zb := roots S hS h3 hbM hb0
    have := mul_ne_zero_of (p j z) b (by omega)
    apply this
    rw [ha0, mul_zero, zero_sub, neg_eq_zero] at hD0
    exact hD0
  -- encode
  let coef : ℕ → F := fun m =>
    if hm : m < h then v.1 ⟨m, hm⟩ else if hm2 : m - h < h then v.2 ⟨m - h, hm2⟩ else 0
  let c : Bits (certificateLength S j) := fun k => fieldBasis.repr (coef (k.val / 24)) ⟨k.val % 24, Nat.mod_lt _ (by norm_num)⟩
  have hblock : ∀ m, m < 2 * h → certBlock S j m c = fun i => fieldBasis.repr (coef m) i := by
    intro m hm
    funext i
    have hlt : m * 24 + i.val < certificateLength S j := by
      unfold certificateLength certificateDim; rw [← hh]; omega
    simp only [certBlock, hlt, dite_true, c]
    have e1 : (m * 24 + i.val) / 24 = m := by omega
    have e2 : (⟨(m * 24 + i.val) % 24, Nat.mod_lt _ (by norm_num)⟩ : Fin 24) = i := by
      ext; simp
    rw [e1, e2]
  have hcA : certA S j c = a := by
    unfold certA
    rw [ha]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [hblock i.val (by unfold certificateDim at hi; omega), decode_repr]
    have hi' : i.val < h := hi
    simp only [coef, hi', dite_true]
    rfl
  have hcB : certB S j c = b := by
    unfold certB
    rw [hb]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [hblock (i.val + certificateDim S j) (by unfold certificateDim at hi ⊢; omega), decode_repr]
    have : ¬ (i.val + certificateDim S j < h) := by unfold certificateDim; omega
    have h2 : i.val + certificateDim S j - h < h := by unfold certificateDim at hi ⊢; omega
    simp only [coef, this, h2, dite_false, dite_true]
    have e : (⟨i.val + certificateDim S j - h, h2⟩ : Fin h) = i := Fin.ext (by
      show i.val + certificateDim S j - h = i.val
      unfold certificateDim; omega)
    rw [e]
  refine ⟨c, ?_, ?_⟩
  · rw [hcA]; exact hA
  · rw [hcA, hcB]; exact sub_eq_zero.mp hD0

end L36

open L36 in
theorem solution (S : Spaces) (p : Prescribed) (hS : S.Good) (hp : PrescribedCorrect S p)
    (j : ℕ) (x z : Bits (radius j)) :
    (distance x z ≤ slack j → ∃ c : Bits (certificateLength S j), Check S p j x z c) ∧
    ((∃ c : Bits (certificateLength S j), Check S p j x z c) → distance x z ≤ 8 * slack j) ∧
    (∀ c : Bits (certificateLength S j), p j x * certA S j c - p j z * certB S j c ≠ 0 →
      ((Finset.univ.filter fun i : Fin (2 * radius j) =>
          p j x i * certA S j c i = p j z i * certB S j c i).card : ℝ) /
        (2 * radius j : ℝ) < 3 / 5) :=
  ⟨part1 S p hS hp j x z, fun ⟨c, hc⟩ => part2 S p hS hp j x z c hc,
    fun c hc => part3 S p hS hp j x z c hc⟩
