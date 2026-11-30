-- Prove2me | solution 1 for ResPCDegreeSize.Main.section_6_degree_le_n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:56.390747+00:00
-- url     : https://prove2.me/submissions/4ae249e2-79a0-4c0d-94d3-66846faa4271

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
import Theorems.hex_87.hex_14.Thm_ResPCDegreeSize_Main_fact_2_2
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxS6

theorem derivable_mono {n p : ℕ} {Q : Set (Poly n p)} {D E : ℕ}
    (hDE : D ≤ E) {f : Poly n p} (h : PCDerivable Q D f) :
    PCDerivable Q E f := by
  induction h with
  | ax hf hd => exact .ax hf (hd.trans hDE)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hDE)

theorem derivable_mono_set {n p : ℕ} {Q Q' : Set (Poly n p)} {D : ℕ}
    (hQ : Q ⊆ Q') {f : Poly n p} (h : PCDerivable Q D f) :
    PCDerivable Q' D f := by
  induction h with
  | ax hf hd => exact .ax (hQ hf) hd
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih hd

theorem CD_mono {n p : ℕ} {Q : Set (Poly n p)} {D E : ℕ} (hDE : D ≤ E) {f : Poly n p}
    (h : f ∈ CD Q D) : f ∈ CD Q E := derivable_mono hDE h

/-- The literal of variable `k` that is true at `a`. -/
noncomputable def lit {n : ℕ} (p : ℕ) (a : Fin n → Bool) (k : Fin n) : Poly n p :=
  if a k then X k else 1 - X k

theorem lit_deg {n p : ℕ} [Fact p.Prime] (a : Fin n → Bool) (k : Fin n) :
    (lit p a k).totalDegree ≤ 1 := by
  unfold lit
  split_ifs
  · simp
  · refine le_trans (totalDegree_sub _ _) (max_le (by simp) (by simp))

theorem eval_lit {n p : ℕ} [Fact p.Prime] (a b : Fin n → Bool) (k : Fin n) :
    eval (cubePoint p b) (lit p a k) = if a k = b k then 1 else 0 := by
  unfold lit cubePoint
  cases ha : a k <;> cases hb : b k <;> simp [ha, hb]

theorem eval_prod_lit {n p : ℕ} [Fact p.Prime] (a b : Fin n → Bool) :
    eval (cubePoint p b) (∏ k, lit p a k) = if a = b then 1 else 0 := by
  rw [map_prod]
  simp only [eval_lit]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h; funext k; exact h k (Finset.mem_univ _)
  · intro h k _; rw [h]

theorem sum_prod_lit {n p : ℕ} : ∑ a : Fin n → Bool, ∏ k, lit p a k = (1 : Poly n p) := by
  have h := (Fintype.prod_sum (fun (k : Fin n) (b : Bool) => (if b then X k else 1 - X k : Poly n p))).symm
  simp only [lit]
  rw [h]
  apply Finset.prod_eq_one
  intro k _
  simp

theorem isML_add {n p : ℕ} {f g : Poly n p} (hf : IsMultilinear f) (hg : IsMultilinear g) :
    IsMultilinear (f + g) := by
  intro m hm i
  classical
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hf m h i
  · exact hg m h i

theorem isML_Cmul {n p : ℕ} (c : ZMod p) {f : Poly n p} (hf : IsMultilinear f) :
    IsMultilinear (C c * f) := by
  intro m hm i
  rw [← smul_eq_C_mul] at hm
  exact hf m (support_smul hm) i

theorem isML_zero {n p : ℕ} : IsMultilinear (0 : Poly n p) := by
  intro m hm; simp at hm

theorem isML_sum {n p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly n p)
    (h : ∀ i ∈ s, IsMultilinear (f i)) : IsMultilinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isML_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isML_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem isML_one {n p : ℕ} : IsMultilinear (1 : Poly n p) := by
  intro m hm i
  classical
  have : m = 0 := by
    by_contra h
    rw [← C_1, support_C] at hm
    split_ifs at hm <;> simp_all
  simp [this]

theorem isML_deg {n p : ℕ} {g : Poly n p} (h : IsMultilinear g) : g.totalDegree ≤ n := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  calc (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
    _ ≤ ∑ i ∈ m.support, 1 := Finset.sum_le_sum (fun i _ => h m hm i)
    _ = m.support.card := by simp
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- CNF part: brute-force derivation of `1` in degree `n`. -/
theorem cnf_part {n p : ℕ} [Fact p.Prime] (F : CNF n) (hF : Unsatisfiable F) :
    (1 : Poly n p) ∈ CD (encoding p F) n := by
  classical
  rw [← sum_prod_lit (p := p)]
  apply Submodule.sum_mem
  intro a _
  -- a falsified clause
  obtain ⟨J, hJ, hfal⟩ : ∃ J ∈ F, ∀ l ∈ J, a l.var ≠ l.pos := by
    by_contra h
    push Not at h
    exact hF ⟨a, fun J hJ => by
      obtain ⟨l, hl, he⟩ := h J hJ
      exact ⟨l, hl, he⟩⟩
  set S := J.image Literal.var with hS
  have hinj : Set.InjOn Literal.var (J : Set (Literal n)) := by
    intro l1 h1 l2 h2 he
    have e1 := hfal l1 h1
    have e2 := hfal l2 h2
    rcases l1 with ⟨v1, b1⟩
    rcases l2 with ⟨v2, b2⟩
    simp only at he e1 e2
    subst he
    have : b1 = b2 := by
      cases b1 <;> cases b2 <;> cases hav : a v1 <;> simp_all
    rw [this]
  have hlit : ∀ l ∈ J, (1 - litPoly p l : Poly n p) = lit p a l.var := by
    intro l hl
    have := hfal l hl
    unfold litPoly lit
    rcases l with ⟨v, b⟩
    cases b <;> cases hav : a v <;> simp_all
  have hfp : falsityPoly p J = ∏ v ∈ S, lit p a v := by
    unfold falsityPoly
    rw [hS, Finset.prod_image hinj]
    exact Finset.prod_congr rfl hlit
  have hprod : ∏ k, lit p a k = falsityPoly p J * ∏ v ∈ Sᶜ, lit p a v := by
    rw [hfp, Finset.prod_mul_prod_compl]
  have hdegS : ∀ T : Finset (Fin n), (∏ v ∈ T, lit p a v).totalDegree ≤ T.card := by
    intro T
    refine le_trans (totalDegree_finsetProd _ _) ?_
    calc ∑ v ∈ T, (lit p a v).totalDegree ≤ ∑ v ∈ T, 1 := Finset.sum_le_sum (fun v _ => lit_deg a v)
      _ = T.card := by simp
  have hcard : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hax : falsityPoly p J ∈ CD (encoding p F) n := by
    apply PCDerivable.ax
    · exact Or.inr ⟨J, hJ, rfl⟩
    · rw [hfp]; exact le_trans (hdegS S) (by omega)
  rw [hprod]
  apply (fact_2_1 (encoding p F) n).2 _ _ hax
  rw [hfp]
  have := hdegS S; have := hdegS Sᶜ
  omega

/-- Polynomial part: brute-force derivation of `1` in degree `n + 1`. -/
theorem poly_part {n p m : ℕ} [Fact p.Prime] (w : Fin m → ℕ) (H : ∀ i, Fin (w i) → Poly n p)
    (hH : PolyUnsatisfiable H) :
    (1 : Poly n p) ∈ CD (polyEncoding H) (n + 1) := by
  classical
  have hBool : boolAxioms n p ⊆ polyEncoding H := Set.subset_union_left
  -- multilinearization step inside CD (n+1)
  have step : ∀ g : Poly n p, g ∈ CD (polyEncoding H) (n + 1) → IsMultilinear g →
      ∀ k : Fin n, ∀ a : Fin n → Bool, ML (g * lit p a k) ∈ CD (polyEncoding H) (n + 1) := by
    intro g hg hgml k a
    have hdeg : (g * lit p a k).totalDegree ≤ n + 1 :=
      le_trans (totalDegree_mul _ _) (by have := isML_deg hgml; have := lit_deg (p := p) a k; omega)
    have h1 : g * lit p a k ∈ CD (polyEncoding H) (n + 1) :=
      (fact_2_1 (polyEncoding H) (n + 1)).2 _ _ hg
        (by have := isML_deg hgml; have := lit_deg (p := p) a k; omega)
    have h2 : g * lit p a k - ML (g * lit p a k) ∈ CD (polyEncoding H) (n + 1) :=
      derivable_mono hdeg (derivable_mono_set hBool (fact_2_2 (g * lit p a k)).2.2.2.2)
    have := Submodule.sub_mem _ h1 h2
    simpa using this
  -- for each assignment a: an element of CD, multilinear, evaluating to c_a * [b = a]
  have hpt : ∀ a : Fin n → Bool, ∃ g : Poly n p, ∃ c : ZMod p, c ≠ 0 ∧
      g ∈ CD (polyEncoding H) (n + 1) ∧ IsMultilinear g ∧
      ∀ b, eval (cubePoint p b) g = if a = b then c else 0 := by
    intro a
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, eval (cubePoint p a) (H i j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hH ⟨a, h⟩
    set Q := ML (∏ j, H i j) with hQ
    have hQml : IsMultilinear Q := (fact_2_2 _).1
    have hQev : ∀ b, eval (cubePoint p b) Q = eval (cubePoint p b) (∏ j, H i j) :=
      (fact_2_2 _).2.1
    have hQmem : Q ∈ CD (polyEncoding H) (n + 1) := by
      apply PCDerivable.ax (Or.inr ⟨i, rfl⟩)
      exact le_trans (isML_deg hQml) (by omega)
    have hind : ∀ s : Finset (Fin n), ∃ g : Poly n p, g ∈ CD (polyEncoding H) (n + 1) ∧
        IsMultilinear g ∧ ∀ b, eval (cubePoint p b) g =
          eval (cubePoint p b) Q * ∏ k ∈ s, eval (cubePoint p b) (lit p a k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨Q, hQmem, hQml, fun b => by simp⟩
      | @insert k s hk ih =>
        obtain ⟨g, hg, hgml, hgev⟩ := ih
        refine ⟨ML (g * lit p a k), step g hg hgml k a, (fact_2_2 _).1, fun b => ?_⟩
        rw [(fact_2_2 _).2.1, map_mul, hgev, Finset.prod_insert hk]
        ring
    obtain ⟨g, hg, hgml, hgev⟩ := hind Finset.univ
    refine ⟨g, eval (cubePoint p a) Q, ?_, hg, hgml, fun b => ?_⟩
    · rw [hQev, map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hi j)
    · rw [hgev, ← map_prod, eval_prod_lit]
      split_ifs with h
      · rw [h]; ring
      · ring
  choose g c hc hgmem hgml hgev using hpt
  set T := ∑ a, C (c a)⁻¹ * g a with hT
  have hTmem : T ∈ CD (polyEncoding H) (n + 1) := by
    apply Submodule.sum_mem
    intro a _
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hgmem a)
  have hTml : IsMultilinear T := isML_sum _ _ (fun a _ => isML_Cmul _ (hgml a))
  have hTev : ∀ b, eval (cubePoint p b) T = eval (cubePoint p b) (1 : Poly n p) := by
    intro b
    rw [hT, map_sum]
    simp only [map_mul, eval_C, hgev, map_one]
    rw [Finset.sum_eq_single b]
    · simp [hc b]
    · intro a _ hab; simp [hab]
    · intro h; exact absurd (Finset.mem_univ b) h
  have e1 : T = ML (1 : Poly n p) := (fact_2_2 (1 : Poly n p)).2.2.1 T hTml hTev
  have e2 : (1 : Poly n p) = ML (1 : Poly n p) :=
    (fact_2_2 (1 : Poly n p)).2.2.1 1 isML_one (fun _ => rfl)
  rw [e2, ← e1]; exact hTmem

end ResPCDegreeSize.AuxS6

open ResPCDegreeSize.AuxS6

theorem solution {n p : ℕ} [Fact p.Prime] :
    (∀ F : CNF n, Unsatisfiable F →
      (1 : Poly n p) ∈ CD (encoding p F) n ∧
      ∀ D : ℕ, (1 : Poly n p) ∉ CD (encoding p F) D → D ≤ n) ∧
    (∀ (r m : ℕ) (w : Fin m → ℕ) (H : ∀ i, Fin (w i) → Poly n p),
      (∀ i j, (H i j).totalDegree ≤ r) → PolyUnsatisfiable H →
      (1 : Poly n p) ∈ CD (polyEncoding H) (n + 1) ∧
      ∀ D : ℕ, (1 : Poly n p) ∉ CD (polyEncoding H) D → D ≤ n) := by
  refine ⟨fun F hF => ?_, fun r m w H _ hH => ?_⟩
  · have h1 := cnf_part (p := p) F hF
    refine ⟨h1, fun D hD => ?_⟩
    by_contra hlt
    exact hD (CD_mono (by omega) h1)
  · have h1 := poly_part w H hH
    refine ⟨h1, fun D hD => ?_⟩
    by_contra hlt
    exact hD (CD_mono (by omega) h1)
