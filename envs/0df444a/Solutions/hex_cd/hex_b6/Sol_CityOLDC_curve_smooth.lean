-- Prove2me | solution 1 for CityOLDC.curve_smooth
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:38:11.488746+00:00
-- url     : https://prove2.me/submissions/b9a1c4d0-0c19-4730-b6f3-ce29ae38e39d

import Mathlib
import Definitions.hex_4b.hex_4d.Def_CityOLDC

-- ===== Prob =====
namespace CityOLDC

open Finset

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop) :
    prob E = prob (fun w => E (e w)) := by
  classical
  unfold prob
  have h1 : (univ.filter E).card = (univ.filter fun w => E (e w)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)).symm
  have h2 : Fintype.card Ω = Fintype.card Ω' := (Fintype.card_congr e).symm
  convert congrArg₂ (fun a b : ℕ => (a : ℝ) / (b : ℝ)) h1 h2 using 3

lemma prob_congr {Ω : Type*} [Fintype Ω] (E E' : Ω → Prop) (h : ∀ w, E w ↔ E' w) :
    prob E = prob E' := by
  have : E = E' := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

end CityOLDC

-- ===== Smooth =====
namespace CityOLDC

open Finset Polynomial

set_option linter.unusedSectionVars false

lemma prob_pi {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (P : ι → X → Prop) :
    prob (fun c : ι → X => ∀ i, P i (c i)) = ∏ i, prob (P i) := by
  classical
  unfold prob
  rw [← Fintype.card_subtype, Fintype.card_pi]
  have : Fintype.card {c : ι → X // ∀ i, P i (c i)} = ∏ i, Fintype.card {x // P i x} := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi), Fintype.card_pi]
  rw [this, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]

lemma prob_fiber {G H : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]
    [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (b : H) :
    prob (fun g => f g = b) = (Fintype.card H : ℝ)⁻¹ := by
  classical
  unfold prob
  have hall : ∀ y, (univ.filter fun g => f g = y).card = (univ.filter fun g => f g = b).card :=
    fun y => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf b)
  have hsum : (univ : Finset G).card = ∑ y : H, (univ.filter fun g => f g = y).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [sum_congr rfl (fun y _ => hall y), sum_const, card_univ, smul_eq_mul, card_univ] at hsum
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [hsum, Nat.cast_mul]
  have hb : (0 : ℝ) < (univ.filter fun g => f g = b).card := by
    obtain ⟨g, hg⟩ := hf b
    exact_mod_cast card_pos.mpr ⟨g, by simp [hg]⟩
  field_simp
  congr 2
  ext g
  simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The linear map `c ↦ (∑ⱼ cⱼ xₗ^(j+1))_{l ∈ S}`. -/
noncomputable def powMap {D : ℕ} (t : ℕ) (pts : Fin (D + 1) → F) (S : Finset (Fin (D + 1))) :
    (Fin t → F) →+ (S → F) where
  toFun c := fun l => ∑ j : Fin t, c j * pts l ^ ((j : ℕ) + 1)
  map_zero' := by funext l; simp
  map_add' a b := by funext l; simp [add_mul, sum_add_distrib]

lemma powMap_surj {D t : ℕ} (pts : Fin (D + 1) → F) (hinj : Function.Injective pts)
    (hnz : ∀ l, pts l ≠ 0) (S : Finset (Fin (D + 1))) (hS : S.card ≤ t) :
    Function.Surjective (powMap t pts S) := by
  intro b
  let b' : Fin (D + 1) → F := fun l => if h : l ∈ S then b ⟨l, h⟩ / pts l else 0
  let g := Lagrange.interpolate S pts b'
  have hg : g.degree < S.card := Lagrange.degree_interpolate_lt _ hinj.injOn
  have hval : ∀ l ∈ S, g.eval (pts l) = b' l := fun l hl =>
    Lagrange.eval_interpolate_at_node _ hinj.injOn hl
  refine ⟨fun j => g.coeff j, ?_⟩
  funext ⟨l, hl⟩
  show ∑ j : Fin t, g.coeff j * pts l ^ ((j : ℕ) + 1) = b ⟨l, hl⟩
  have hsum : ∑ j : Fin t, g.coeff j * pts l ^ ((j : ℕ) + 1) = pts l * g.eval (pts l) := by
    by_cases hg0 : g = 0
    · simp [hg0]
    have hnd : g.natDegree < t := by
      have := (natDegree_lt_iff_degree_lt hg0).mpr hg
      omega
    rw [eval_eq_sum_range' hnd, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, hval l hl]
  simp only [b', dif_pos hl]
  field_simp [hnz l]

end CityOLDC

namespace CityOLDC

open Finset Polynomial

theorem curve_smooth' (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d t D : ℕ)
    (pts : Fin (D + 1) → F) (hinj : Function.Injective pts) (hnz : ∀ l, pts l ≠ 0) :
    (rmLDC F m d t D pts).Smooth t := by
  intro z S hS v
  have key : prob (fun c : Fin m → Fin t → F => ∀ l ∈ S, curve F z c (pts l) = v l) =
      prob (fun c : Fin m → Fin t → F =>
        ∀ h, powMap t pts S (c h) = fun l : S => v l h - z h) := by
    apply prob_congr
    intro c
    constructor
    · intro H h
      funext ⟨l, hl⟩
      have := congrFun (H l hl) h
      simp only [curve] at this
      show ∑ j : Fin t, c h j * pts l ^ ((j : ℕ) + 1) = v l h - z h
      rw [← this]; ring
    · intro H l hl
      funext h
      have := congrFun (H h) ⟨l, hl⟩
      change ∑ j : Fin t, c h j * pts l ^ ((j : ℕ) + 1) = v l h - z h at this
      simp only [curve]
      rw [this]; ring
  change prob (fun c : Fin m → Fin t → F => ∀ l ∈ S, curve F z c (pts l) = v l) = _
  rw [key, prob_pi (fun h (ch : Fin t → F) => powMap t pts S ch = fun l : S => v l h - z h)]
  rw [prod_congr rfl (fun h _ => prob_fiber _ (powMap_surj pts hinj hnz S hS) _)]
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe,
    Nat.cast_pow]
  rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end CityOLDC

open CityOLDC in
theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d t D : ℕ)
    (pts : Fin (D + 1) → F) (hinj : Function.Injective pts) (hnz : ∀ l, pts l ≠ 0) :
    (rmLDC F m d t D pts).Smooth t :=
  CityOLDC.curve_smooth' F m d t D pts hinj hnz
