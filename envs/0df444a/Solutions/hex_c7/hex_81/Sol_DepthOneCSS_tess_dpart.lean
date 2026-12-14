-- Prove2me | solution 1 for DepthOneCSS.tess_dpart
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:49:35.984389+00:00
-- url     : https://prove2.me/submissions/3e4139aa-12fa-4c00-9d33-a78e6892fea1

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_c781f261

section Gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma supp_ind (S : Finset ι) : supp (ind S) = S := by
  ext x; simp [supp, ind]

lemma wt_ind (S : Finset ι) : wt (ind S) = S.card := by rw [wt, supp_ind]

lemma ind_supp (v : BVec ι) : ind (supp v) = v := by
  funext x
  rcases zmod2_cases (v x) with h | h <;> simp [ind, supp, h]

lemma eq_zero_of_supp (v : BVec ι) (h : supp v = ∅) : v = 0 := by
  rw [← ind_supp v, h]; funext x; simp [ind]

lemma sum_ind_mul (S : Finset ι) (f : ι → ZMod 2) : ∑ x, ind S x * f x = ∑ x ∈ S, f x := by
  simp [ind, ite_mul, Finset.sum_ite_mem]

lemma sum_mul_ind (S : Finset ι) (f : ι → ZMod 2) : ∑ x, f x * ind S x = ∑ x ∈ S, f x := by
  simp [ind, mul_ite, Finset.sum_ite_mem]

lemma sum_eq_card (v : BVec ι) : ∑ x, v x = ((supp v).card : ZMod 2) := by
  conv_lhs => rw [← ind_supp v]
  simp [ind, Finset.sum_ite_mem]

end Gen

section Aff

abbrev V (n : ℕ) := Fin n → ZMod 2

lemma zadd_self (z : ZMod 2) : z + z = 0 := by revert z; decide

lemma vadd_self {n : ℕ} (a : V n) : a + a = 0 := funext fun i => zadd_self (a i)

lemma veq_of_add_eq_zero {n : ℕ} {a b : V n} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, vadd_self, add_zero, zero_add] at this
  exact this

def affFun {n : ℕ} (c0 : ZMod 2) (c : Fin n → ZMod 2) : BVec (V n) :=
  fun x => c0 + ∑ i, c i * x i

def affMap (n : ℕ) : (ZMod 2 × (Fin n → ZMod 2)) →ₗ[ZMod 2] BVec (V n) where
  toFun p := affFun p.1 p.2
  map_add' p q := by
    funext x
    simp only [affFun, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    funext x
    simp only [affFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add, mul_assoc]

lemma affMap_apply {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) (x : V n) :
    affMap n p x = p.1 + ∑ i, p.2 i * x i := rfl

lemma mem_perp_aff {n : ℕ} (w : BVec (V n)) :
    w ∈ perp (LinearMap.range (affMap n)) ↔ (∑ x, w x = 0) ∧ ∀ i, ∑ x, x i * w x = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h (affMap n (1, 0)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct] using this
    · have := h (affMap n (0, Pi.single i 1)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct, Pi.single_apply] using this
  · rintro ⟨h1, h2⟩ y ⟨p, rfl⟩
    show ∑ x, (p.1 + ∑ i, p.2 i * x i) * w x = 0
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← Finset.mul_sum, h1, mul_zero, zero_add, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h2 i, mul_zero]

lemma perp_aff_props {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n))) :
    ((supp w).card : ZMod 2) = 0 ∧ (supp w).sum id = 0 := by
  rw [mem_perp_aff] at hw
  obtain ⟨h1, h2⟩ := hw
  refine ⟨by rw [← sum_eq_card]; exact h1, ?_⟩
  funext i
  rw [Finset.sum_apply]
  simp only [id, Pi.zero_apply]
  rw [← h2 i]
  conv_rhs => rw [← ind_supp w]
  rw [sum_mul_ind]

lemma perp_aff_wt {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n)))
    (h0 : w ≠ 0) : 4 ≤ wt w := by
  obtain ⟨hc, hs⟩ := perp_aff_props w hw
  unfold wt
  by_contra hlt
  push Not at hlt
  have hne : supp w ≠ ∅ := fun h => h0 (eq_zero_of_supp w h)
  generalize hS : supp w = S at hc hs hne hlt
  interval_cases hk : S.card
  · exact hne (Finset.card_eq_zero.mp hk)
  · simp at hc
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
    rw [Finset.sum_pair hab] at hs
    exact hab (veq_of_add_eq_zero hs)
  · exact absurd hc (by decide)

end Aff

section Tess

lemma affMap_decomp {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) :
    affMap n p = p.1 • affMap n (1, 0) + ∑ i, p.2 i • affMap n (0, Pi.single i 1) := by
  funext x
  simp [affMap_apply, Finset.sum_apply, Pi.single_apply]

lemma ind_coord {n : ℕ} (i : Fin n) :
    ind (univ.filter fun x : V n => x i = 1) = affMap n (0, Pi.single i 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', zero_add]
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma ind_even : ind (univ.filter fun x : TVert => ∑ i, x i = 0) = affMap 4 (1, fun _ => 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, one_mul]
  generalize ∑ i, x i = s
  rcases zmod2_cases s with h | h <;> simp [h]; decide

lemma tess_SX_eq : tesseract.SX = LinearMap.range (affMap 4) := by
  apply le_antisymm
  · show Submodule.span (ZMod 2) _ ≤ _
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv
    rcases hv with ⟨i, rfl⟩ | rfl
    · rw [ind_coord]; exact ⟨_, rfl⟩
    · rw [ind_even]; exact ⟨_, rfl⟩
  · have hc : ∀ i : Fin 4, affMap 4 (0, Pi.single i 1) ∈ tesseract.SX := by
      intro i
      rw [← ind_coord]
      apply Submodule.subset_span
      simp
    have he : affMap 4 (1, fun _ => 1) ∈ tesseract.SX := by
      rw [← ind_even]
      apply Submodule.subset_span
      simp
    have h1 : affMap 4 (1, 0) ∈ tesseract.SX := by
      have : affMap 4 (1, 0) = affMap 4 (1, fun _ => 1) - ∑ i, affMap 4 (0, Pi.single i 1) := by
        rw [affMap_decomp (1, fun _ => 1)]
        simp
      rw [this]
      exact sub_mem he (sum_mem fun i _ => hc i)
    rintro v ⟨p, rfl⟩
    rw [affMap_decomp]
    exact add_mem (Submodule.smul_mem _ _ h1) (sum_mem fun i _ => Submodule.smul_mem _ _ (hc i))

lemma tess_SZ_eq : tesseract.SZ = LinearMap.range (affMap 4) := tess_SX_eq

lemma affMap_injective (n : ℕ) : Function.Injective (affMap n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : p.1 = 0 := by
    have := congrFun hp 0
    simpa [affMap_apply] using this
  have h1 : ∀ i, p.2 i = 0 := by
    intro i
    have := congrFun hp (Pi.single i 1)
    simpa [affMap_apply, h0, Pi.single_apply] using this
  ext
  · exact h0
  · exact h1 _

lemma finrank_aff (n : ℕ) : Module.finrank (ZMod 2) (LinearMap.range (affMap n)) = n + 1 := by
  rw [LinearMap.finrank_range_of_inj (affMap_injective n)]
  simp [Module.finrank_prod]
  ring

lemma aff4_selforth : ∀ p : ZMod 2 × (Fin 4 → ZMod 2),
    (∑ x : TVert, affMap 4 p x = 0) ∧ ∀ i, ∑ x : TVert, x i * affMap 4 p x = 0 := by
  simp only [affMap_apply, Fin.sum_univ_four]
  decide

lemma aff4_wt : ∀ p : ZMod 2 × (Fin 4 → ZMod 2), wt (affMap 4 p) ≠ 4 := by
  simp only [wt, supp, affMap_apply, Fin.sum_univ_four]
  decide

lemma finrank_bvec {ι : Type*} [Fintype ι] : Module.finrank (ZMod 2) (BVec ι) = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card (ZMod 2)

lemma dot_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).Nondegenerate := by
  constructor
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this

lemma finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι)) :
    Module.finrank (ZMod 2) (perp Y) = Fintype.card ι - Module.finrank (ZMod 2) Y := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg, finrank_bvec]

abbrev RM14 : Submodule (ZMod 2) (BVec TVert) := LinearMap.range (affMap 4)

lemma tess_LX (v : BVec TVert) : v ∈ tesseract.LX ↔ v ∈ perp RM14 ∧ v ∉ RM14 := by
  show v ∈ perp tesseract.SZ ∧ v ∉ tesseract.SX ↔ _
  rw [tess_SX_eq, tess_SZ_eq]

lemma tess_LZ (v : BVec TVert) : v ∈ tesseract.LZ ↔ v ∈ perp RM14 ∧ v ∉ RM14 := by
  show v ∈ perp tesseract.SX ∧ v ∉ tesseract.SZ ↔ _
  rw [tess_SX_eq, tess_SZ_eq]

lemma LX_wt (v : BVec TVert) (hv : v ∈ perp RM14 ∧ v ∉ RM14) : 4 ≤ wt v :=
  perp_aff_wt v hv.1 (fun h => hv.2 (h ▸ Submodule.zero_mem _))

lemma isPlane_iff (P : Finset TVert) : IsPlane P ↔ P.card = 4 ∧ P.sum id = 0 := by
  constructor
  · rintro ⟨x, u, v, hu, hv, huv, rfl⟩
    have huv' : u + v ≠ 0 := fun h => huv (veq_of_add_eq_zero h)
    have key : ∀ a b : TVert, a ≠ b → x + a ≠ x + b := fun a b h e => h (add_left_cancel e)
    have huuv : u ≠ u + v := by
      intro h
      apply hv
      have := congrArg (u + ·) h
      simpa [← add_assoc, vadd_self] using this.symm
    have hvuv : v ≠ u + v := by
      intro h
      apply hu
      have := congrArg (· + v) h
      simpa [add_assoc, vadd_self] using this.symm
    have n3 : x + v ≠ x + u + v := by rw [add_assoc]; exact key _ _ hvuv
    have n2 : x + u ∉ ({x + v, x + u + v} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [add_assoc]
      exact ⟨key _ _ huv, key _ _ huuv⟩
    have nz : ∀ b : TVert, b ≠ 0 → x ≠ x + b :=
      fun b h e => h (add_left_cancel (e.symm.trans (add_zero x).symm))
    have n1 : x ∉ ({x + u, x + v, x + u + v} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rw [add_assoc]
      exact ⟨nz _ hu, nz _ hv, nz _ huv'⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair n3]
    · rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3]
      simp only [id]
      have : x + (x + u + (x + v + (x + u + v))) = (x + x) + (x + x) + (u + u) + (v + v) := by
        abel
      rw [this]
      simp [vadd_self]
  · rintro ⟨hc, hs⟩
    obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hc
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp ht
    have hat' := hat
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat'
    obtain ⟨hab, hac, had⟩ := hat'
    have hb' : b ∉ ({c, d} : Finset TVert) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hbd⟩
    rw [Finset.sum_insert hat, Finset.sum_insert hb', Finset.sum_pair hcd] at hs
    simp only [id] at hs
    have hd : d = a + b + c := by
      apply veq_of_add_eq_zero
      have : d + (a + b + c) = a + (b + (c + d)) := by abel
      rw [this, hs]
    refine ⟨a, a + b, a + c, ?_, ?_, ?_, ?_⟩
    · intro h; exact hab (veq_of_add_eq_zero h)
    · intro h; exact hac (veq_of_add_eq_zero h)
    · intro h; exact hbc (add_left_cancel h)
    · have e1 : a + (a + b) = b := by rw [← add_assoc, vadd_self, zero_add]
      have e2 : a + (a + c) = c := by rw [← add_assoc, vadd_self, zero_add]
      have e3 : b + (a + c) = d := by rw [hd]; abel
      rw [e1, e2, e3]

lemma plane_mem (P : Finset TVert) (hP : IsPlane P) : ind P ∈ perp RM14 ∧ ind P ∉ RM14 := by
  rw [isPlane_iff] at hP
  constructor
  · rw [mem_perp_aff]
    constructor
    · rw [sum_eq_card, supp_ind, hP.1]; decide
    · intro i
      rw [sum_mul_ind]
      have := congrFun hP.2 i
      rw [Finset.sum_apply] at this
      simpa using this
  · rintro ⟨p, hp⟩
    apply aff4_wt p
    rw [hp, wt_ind, hP.1]

lemma P0_plane : IsPlane (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0) := by
  rw [isPlane_iff]; decide

lemma P0_card : (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0).card = 4 := by decide

lemma tess_dX : tesseract.dX = 4 := by
  apply le_antisymm
  · have hm := plane_mem _ P0_plane
    calc tesseract.dX ≤ (wt (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) : ℕ∞) :=
          iInf₂_le _ ((tess_LX _).mpr hm)
      _ = 4 := by rw [wt_ind, P0_card]; rfl
  · apply le_iInf₂
    intro v hv
    exact_mod_cast LX_wt v ((tess_LX v).mp hv)

lemma tess_dZ : tesseract.dZ = 4 := by
  apply le_antisymm
  · have hm := plane_mem _ P0_plane
    calc tesseract.dZ ≤ (wt (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) : ℕ∞) :=
          iInf₂_le _ ((tess_LZ _).mpr hm)
      _ = 4 := by rw [wt_ind, P0_card]; rfl
  · apply le_iInf₂
    intro v hv
    exact_mod_cast LX_wt v ((tess_LZ v).mp hv)

lemma tess_dist : tesseract.dist = 4 := by
  rw [CSSCode.dist, tess_dX, tess_dZ, min_self]


lemma supp_sub_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    supp a ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

lemma supp_sub_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    supp b ⊆ pauliSupp a b := by
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

lemma pauliSupp_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a : BVec ι) :
    pauliSupp a 0 = supp a := by
  ext i; simp [pauliSupp, supp]

lemma pauliSupp_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι] (b : BVec ι) :
    pauliSupp 0 b = supp b := by
  ext i; simp [pauliSupp, supp]

lemma partsMet_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [DecidableEq β]
    (B : ι → β) {s t : Finset ι} (h : s ⊆ t) :
    CSSCode.partsMet B s ≤ CSSCode.partsMet B t :=
  Finset.card_le_card (Finset.image_subset_image h)

lemma partDist_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) {β : Type*}
    [DecidableEq β] (B : ι → β) :
    C.partDist B = min (⨅ v ∈ C.LX, (CSSCode.partsMet B (supp v) : ℕ∞))
      (⨅ v ∈ C.LZ, (CSSCode.partsMet B (supp v) : ℕ∞)) := by
  apply le_antisymm
  · apply le_min
    · apply le_iInf₂
      intro v hv
      have hnt : C.IsNontrivialLogical v 0 := ⟨hv.1, (perp C.SX).zero_mem, fun h => hv.2 h.1⟩
      calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp v 0) : ℕ∞) :=
            iInf₂_le (v, (0 : BVec ι)) hnt
        _ = _ := by rw [pauliSupp_zero_right]
    · apply le_iInf₂
      intro v hv
      have hnt : C.IsNontrivialLogical 0 v := ⟨(perp C.SZ).zero_mem, hv.1, fun h => hv.2 h.2⟩
      calc C.partDist B ≤ (CSSCode.partsMet B (pauliSupp 0 v) : ℕ∞) :=
            iInf₂_le ((0 : BVec ι), v) hnt
        _ = _ := by rw [pauliSupp_zero_left]
  · unfold CSSCode.partDist
    apply le_iInf₂
    rintro ⟨a, b⟩ ⟨ha, hb, hnt⟩
    by_cases haX : a ∈ C.SX
    · have hbL : b ∈ C.LZ := ⟨hb, fun h => hnt ⟨haX, h⟩⟩
      calc _ ≤ ⨅ v ∈ C.LZ, (CSSCode.partsMet B (supp v) : ℕ∞) := min_le_right _ _
        _ ≤ (CSSCode.partsMet B (supp b) : ℕ∞) := iInf₂_le b hbL
        _ ≤ _ := by exact_mod_cast partsMet_mono B (supp_sub_right a b)
    · have haL : a ∈ C.LX := ⟨ha, haX⟩
      calc _ ≤ ⨅ v ∈ C.LX, (CSSCode.partsMet B (supp v) : ℕ∞) := min_le_left _ _
        _ ≤ (CSSCode.partsMet B (supp a) : ℕ∞) := iInf₂_le a haL
        _ ≤ _ := by exact_mod_cast partsMet_mono B (supp_sub_left a b)

lemma tess_partDist_eq {β : Type*} [DecidableEq β] (B : TVert → β) :
    tesseract.partDist B = ⨅ v ∈ tesseract.LX, (CSSCode.partsMet B (supp v) : ℕ∞) := by
  rw [partDist_eq]
  have : tesseract.LZ = tesseract.LX := by
    ext v; rw [tess_LX, tess_LZ]
  rw [this, min_self]

lemma partsMet_ge_two {β : Type*} [DecidableEq β] (B : TVert → β)
    (hB : ∀ b, (univ.filter fun x => B x = b).card ≤ 2) (s : Finset TVert) (hs : 3 ≤ s.card) :
    2 ≤ CSSCode.partsMet B s := by
  unfold CSSCode.partsMet
  by_contra h
  push Not at h
  have h1 : (s.image B).card ≤ 1 := by omega
  obtain ⟨x0, hx0⟩ : s.Nonempty := by rw [← Finset.card_pos]; omega
  have hsub : s ⊆ univ.filter fun x => B x = B x0 := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and]
    exact Finset.card_le_one.mp h1 _ (mem_image_of_mem B hy) _ (mem_image_of_mem B hx0)
  have := card_le_card hsub
  have := hB (B x0)
  omega

lemma tess_partDist_ge_two {β : Type*} [DecidableEq β] (B : TVert → β)
    (hB : ∀ b, (univ.filter fun x => B x = b).card ≤ 2) : 2 ≤ tesseract.partDist B := by
  rw [tess_partDist_eq]
  apply le_iInf₂
  intro v hv
  have hw := LX_wt v ((tess_LX v).mp hv)
  unfold wt at hw
  exact_mod_cast partsMet_ge_two B hB (supp v) (by omega)

lemma tess_partDist_le {β : Type*} [DecidableEq β] (B : TVert → β) (P : Finset TVert)
    (hP : IsPlane P) : tesseract.partDist B ≤ (CSSCode.partsMet B P : ℕ∞) := by
  rw [tess_partDist_eq]
  have hm := plane_mem P hP
  calc _ ≤ (CSSCode.partsMet B (supp (ind P)) : ℕ∞) := iInf₂_le _ ((tess_LX _).mpr hm)
    _ = _ := by rw [supp_ind]

lemma tess_partDist_two {β : Type*} [DecidableEq β] (B : TVert → β) (P : Finset TVert)
    (hP : IsPlane P) (hB : ∀ b, (univ.filter fun x => B x = b).card ≤ 2)
    (h2 : CSSCode.partsMet B P = 2) : tesseract.partDist B = 2 := by
  apply le_antisymm
  · calc _ ≤ (CSSCode.partsMet B P : ℕ∞) := tess_partDist_le B P hP
      _ = 2 := by rw [h2]; rfl
  · exact tess_partDist_ge_two B hB

def PT : Finset TVert := {tv 0 0 0 0, tv 0 0 0 1, tv 1 0 0 0, tv 1 0 0 1}
def PS : Finset TVert := {tv 1 0 0 0, tv 1 0 0 1, tv 1 1 0 0, tv 1 1 0 1}
def PC : Finset TVert := {tv 0 1 0 1, tv 1 0 1 0, tv 0 1 1 0, tv 1 0 0 1}
def PX : Finset TVert := {tv 0 0 1 0, tv 1 0 1 1, tv 0 0 1 1, tv 1 0 1 0}

lemma PT_plane : IsPlane PT := by rw [isPlane_iff]; unfold PT tv; decide
lemma PS_plane : IsPlane PS := by rw [isPlane_iff]; unfold PS tv; decide
lemma PC_plane : IsPlane PC := by rw [isPlane_iff]; unfold PC tv; decide
lemma PX_plane : IsPlane PX := by rw [isPlane_iff]; unfold PX tv; decide

lemma T_fib : ∀ b : TVert, (univ.filter fun x => tessTPartition x = b).card ≤ 2 := by
  unfold tessTPartition; decide
lemma S_fib : ∀ b : TVert, (univ.filter fun x => tessSwapPartition x = b).card ≤ 2 := by
  unfold tessSwapPartition; decide
lemma C_fib : ∀ b : TVert, (univ.filter fun x => pairPartition tessSCZPairs x = b).card ≤ 2 := by
  unfold pairPartition tessSCZPairs tv; decide
lemma X_fib : ∀ b : TVert, (univ.filter fun x => pairPartition tessSXPairs x = b).card ≤ 2 := by
  unfold pairPartition tessSXPairs tv; decide

lemma T_met : CSSCode.partsMet tessTPartition PT = 2 := by
  unfold CSSCode.partsMet tessTPartition PT tv; decide
lemma S_met : CSSCode.partsMet tessSwapPartition PS = 2 := by
  unfold CSSCode.partsMet tessSwapPartition PS tv; decide
lemma C_met : CSSCode.partsMet (pairPartition tessSCZPairs) PC = 2 := by
  unfold CSSCode.partsMet pairPartition tessSCZPairs PC tv; decide
lemma X_met : CSSCode.partsMet (pairPartition tessSXPairs) PX = 2 := by
  unfold CSSCode.partsMet pairPartition tessSXPairs PX tv; decide

lemma tess_partDist_id : tesseract.partDist id = 4 := by
  rw [tess_partDist_eq]
  apply le_antisymm
  · have hm := plane_mem _ P0_plane
    calc _ ≤ (CSSCode.partsMet id (supp (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)))
          : ℕ∞) := iInf₂_le _ ((tess_LX _).mpr hm)
      _ = 4 := by
        rw [supp_ind, CSSCode.partsMet, Finset.image_id, P0_card]; rfl
  · apply le_iInf₂
    intro v hv
    have hw := LX_wt v ((tess_LX v).mp hv)
    rw [CSSCode.partsMet, Finset.image_id]
    exact_mod_cast hw

section Prod

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

end Prod

lemma prod_perp_left (v : BVec (TVert ⊕ TVert)) (h : v ∈ perp (prodSub RM14 RM14)) :
    (fun x => v (Sum.inl x)) ∈ perp RM14 := by
  rw [mem_perp] at h ⊢
  intro y hy
  have := h (joinVec y 0) ((mem_prodSub_join _ _ _ _).mpr ⟨hy, Submodule.zero_mem _⟩)
  rw [← joinVec_parts v, joinVec_dot] at this
  simpa using this

lemma prod_perp_right (v : BVec (TVert ⊕ TVert)) (h : v ∈ perp (prodSub RM14 RM14)) :
    (fun x => v (Sum.inr x)) ∈ perp RM14 := by
  rw [mem_perp] at h ⊢
  intro y hy
  have := h (joinVec 0 y) ((mem_prodSub_join _ _ _ _).mpr ⟨Submodule.zero_mem _, hy⟩)
  rw [← joinVec_parts v, joinVec_dot] at this
  simpa using this

lemma prod_lower (v : BVec (TVert ⊕ TVert)) (h1 : v ∈ perp (prodSub RM14 RM14))
    (h2 : v ∉ prodSub RM14 RM14) : 4 ≤ CSSCode.partsMet blockPairPart (supp v) := by
  rw [mem_prodSub] at h2
  unfold CSSCode.partsMet
  by_cases hl : (fun x => v (Sum.inl x)) ∈ RM14
  · have hr : (fun x => v (Sum.inr x)) ∉ RM14 := fun h => h2 ⟨hl, h⟩
    have hw := LX_wt _ ⟨prod_perp_right v h1, hr⟩
    refine le_trans hw (Finset.card_le_card ?_)
    intro x hx
    simp only [supp, mem_filter, mem_univ, true_and] at hx
    exact mem_image.mpr ⟨Sum.inr x, by simp [supp, hx], rfl⟩
  · have hw := LX_wt _ ⟨prod_perp_left v h1, hl⟩
    refine le_trans hw (Finset.card_le_card ?_)
    intro x hx
    simp only [supp, mem_filter, mem_univ, true_and] at hx
    exact mem_image.mpr ⟨Sum.inl x, by simp [supp, hx], rfl⟩

lemma prod_witness :
    joinVec (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) (0 : BVec TVert) ∈
      perp (prodSub RM14 RM14) ∧
    joinVec (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) (0 : BVec TVert) ∉
      prodSub RM14 RM14 := by
  have hm := plane_mem _ P0_plane
  constructor
  · rw [mem_perp]
    intro y hy
    rw [mem_prodSub] at hy
    have h1 := (mem_perp _ _).mp hm.1 _ hy.1
    rw [← joinVec_parts y, joinVec_dot, h1]
    simp
  · intro h
    rw [mem_prodSub_join] at h
    exact hm.2 h.1

lemma prod_witness_met :
    CSSCode.partsMet blockPairPart
      (supp (joinVec (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) (0 : BVec TVert)))
      = 4 := by
  unfold CSSCode.partsMet
  have : (supp (joinVec (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0))
      (0 : BVec TVert))).image blockPairPart = univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0 := by
    ext y
    simp only [mem_image, supp, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      cases z with
      | inl x => simpa [joinVec, ind, blockPairPart] using hz
      | inr x => simp [joinVec] at hz
    · intro hy
      exact ⟨Sum.inl y, by simp [joinVec, ind, hy], rfl⟩
  rw [this, P0_card]

lemma prod_partDist : (tesseract.prod tesseract).partDist blockPairPart = 4 := by
  rw [partDist_eq]
  have hL : ∀ v, v ∈ (tesseract.prod tesseract).LX ↔
      v ∈ perp (prodSub RM14 RM14) ∧ v ∉ prodSub RM14 RM14 := by
    intro v
    show v ∈ perp (prodSub tesseract.SZ tesseract.SZ) ∧ v ∉ prodSub tesseract.SX tesseract.SX ↔ _
    rw [tess_SX_eq, tess_SZ_eq]
  have hL' : ∀ v, v ∈ (tesseract.prod tesseract).LZ ↔
      v ∈ perp (prodSub RM14 RM14) ∧ v ∉ prodSub RM14 RM14 := by
    intro v
    show v ∈ perp (prodSub tesseract.SX tesseract.SX) ∧ v ∉ prodSub tesseract.SZ tesseract.SZ ↔ _
    rw [tess_SX_eq, tess_SZ_eq]
  have key : ∀ L : Set (BVec (TVert ⊕ TVert)), (∀ v, v ∈ L ↔
      v ∈ perp (prodSub RM14 RM14) ∧ v ∉ prodSub RM14 RM14) →
      ⨅ v ∈ L, (CSSCode.partsMet blockPairPart (supp v) : ℕ∞) = 4 := by
    intro L hLL
    apply le_antisymm
    · calc _ ≤ (CSSCode.partsMet blockPairPart (supp (joinVec
            (ind (univ.filter fun x : TVert => x 0 = 0 ∧ x 1 = 0)) (0 : BVec TVert))) : ℕ∞) :=
            iInf₂_le _ ((hLL _).mpr prod_witness)
        _ = 4 := by rw [prod_witness_met]; rfl
    · apply le_iInf₂
      intro v hv
      have := (hLL v).mp hv
      exact_mod_cast prod_lower v this.1 this.2
  rw [key _ hL, key _ hL', min_self]

end Tess

end P2M_c781f261

open P2M_c781f261 in
theorem solution :
    tesseract.partDist tessTPartition = 2 ∧
    tesseract.partDist tessSwapPartition = 2 ∧
    tesseract.partDist (pairPartition tessSCZPairs) = 2 ∧
    tesseract.partDist (pairPartition tessSXPairs) = 2 ∧
    tesseract.partDist id = 4 ∧ tesseract.dist = 4 ∧
    (tesseract.prod tesseract).partDist blockPairPart = 4 :=
  ⟨tess_partDist_two _ PT PT_plane T_fib T_met,
    tess_partDist_two _ PS PS_plane S_fib S_met,
    tess_partDist_two _ PC PC_plane C_fib C_met,
    tess_partDist_two _ PX PX_plane X_fib X_met,
    tess_partDist_id, tess_dist, prod_partDist⟩
