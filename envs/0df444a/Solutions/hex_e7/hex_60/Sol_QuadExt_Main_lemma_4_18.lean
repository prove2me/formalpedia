-- Prove2me | solution 1 for QuadExt.Main.lemma_4_18
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T03:43:12.81015+00:00
-- url     : https://prove2.me/submissions/e27ac1f6-65e5-4308-8156-27ac3b9ec06d

import Mathlib
import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Definitions.hex_70.hex_90.Def_QuadExt_Main_Sources
import Definitions.hex_ad.hex_e4.Def_QuadExt_Main_Closeness

noncomputable section
open Classical

namespace QuadExt.Main
namespace Q418

variable {α β : Type} [Fintype α] [Fintype β]

lemma map_toReal (p : PMF β) (f : β → α) (x : α) :
    ((p.map f) x).toReal = ∑ u, if f u = x then (p u).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ => by
    split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h : f u = x
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

lemma pmf_sum (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x), h]
  simp

lemma prob_eq (μ : PMF α) (E : α → Prop) :
    prob μ E = ∑ a, if E a then (μ a).toReal else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, tsum_fintype (L := SummationFilter.unconditional α),
    ENNReal.toReal_sum (fun a _ => by
    unfold Set.indicator; split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold Set.indicator
  by_cases h : E a
  · rw [if_pos (show a ∈ {a | E a} from h), if_pos h]
  · rw [if_neg (show a ∉ {a | E a} from h), if_neg h]; simp

lemma pmf_pos_sup [Nonempty α] (p : PMF α) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun x => (p x).toReal) := by
  by_contra h
  push Not at h
  have : ∑ x, (p x).toReal ≤ 0 := Finset.sum_nonpos (fun x _ =>
    le_trans (Finset.le_sup' (fun x => (p x).toReal) (Finset.mem_univ x)) h)
  rw [pmf_sum] at this
  norm_num at this

/-! ### Real-valued objects -/

variable (f : β → α) (𝒮 : PMF (Finset β)) (Q : PMF α)

def w (s : Finset β) : ℝ := (𝒮 s).toReal
def p (x : α) : ℝ := ∑ u, if f u = x then 1 / (Fintype.card β : ℝ) else 0
def ps (s : Finset β) (x : α) : ℝ :=
  ∑ u, if f u = x then (if u ∈ s then 1 / (s.card : ℝ) else 0) else 0
def q (x : α) : ℝ := (Q x).toReal
def m (x : α) : ℝ := min (p f x) (q Q x)
def r (x : α) : ℝ := if p f x = 0 then 0 else m f Q x / p f x
def A (s : Finset β) (x : α) : ℝ := ps f s x * r f Q x
def bt (s : Finset β) : ℝ := ∑ x, (ps f s x - A f Q s x)
def t : ℝ := ∑ x, (p f x - m f Q x)
def R (x : α) : ℝ := if t f Q = 0 then q Q x else (q Q x - m f Q x) / t f Q
def qs (s : Finset β) (x : α) : ℝ := A f Q s x + bt f Q s * R f Q x

lemma p_nonneg (x : α) : 0 ≤ p f x :=
  Finset.sum_nonneg (fun u _ => by split_ifs <;> positivity)

lemma ps_nonneg (s : Finset β) (x : α) : 0 ≤ ps f s x :=
  Finset.sum_nonneg (fun u _ => by split_ifs <;> positivity)

lemma q_nonneg (x : α) : 0 ≤ q Q x := ENNReal.toReal_nonneg

lemma w_nonneg (s : Finset β) : 0 ≤ w 𝒮 s := ENNReal.toReal_nonneg

lemma sum_p [Nonempty β] : ∑ x, p f x = 1 := by
  unfold p
  rw [Finset.sum_comm]
  have : ∀ u : β, (∑ x, if f u = x then 1 / (Fintype.card β : ℝ) else 0) =
      1 / (Fintype.card β : ℝ) := fun u => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma sum_ps (s : Finset β) (hs : s.Nonempty) : ∑ x, ps f s x = 1 := by
  unfold ps
  rw [Finset.sum_comm]
  have : ∀ u : β, (∑ x, if f u = x then (if u ∈ s then 1 / (s.card : ℝ) else 0) else 0) =
      (if u ∈ s then 1 / (s.card : ℝ) else 0) := fun u => by
    rw [Finset.sum_ite_eq]; simp
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
  field_simp

lemma sum_q : ∑ x, q Q x = 1 := pmf_sum Q

lemma m_nonneg (x : α) : 0 ≤ m f Q x := le_min (p_nonneg f x) (q_nonneg Q x)
lemma m_le_p (x : α) : m f Q x ≤ p f x := min_le_left _ _
lemma m_le_q (x : α) : m f Q x ≤ q Q x := min_le_right _ _

lemma r_nonneg (x : α) : 0 ≤ r f Q x := by
  unfold r; split_ifs
  · exact le_refl _
  · exact div_nonneg (m_nonneg f Q x) (p_nonneg f x)

lemma r_le_one (x : α) : r f Q x ≤ 1 := by
  unfold r; split_ifs with h
  · norm_num
  · rw [div_le_one (lt_of_le_of_ne (p_nonneg f x) (Ne.symm h))]; exact m_le_p f Q x

lemma r_mul (x : α) : r f Q x * p f x = m f Q x := by
  unfold r; split_ifs with h
  · rw [zero_mul]
    have := m_le_p f Q x; have := m_nonneg f Q x; rw [h] at *; linarith
  · field_simp

lemma A_nonneg (s : Finset β) (x : α) : 0 ≤ A f Q s x :=
  mul_nonneg (ps_nonneg f s x) (r_nonneg f Q x)

lemma A_le (s : Finset β) (x : α) : A f Q s x ≤ ps f s x := by
  unfold A
  calc ps f s x * r f Q x ≤ ps f s x * 1 :=
        mul_le_mul_of_nonneg_left (r_le_one f Q x) (ps_nonneg f s x)
    _ = ps f s x := mul_one _

lemma bt_nonneg (s : Finset β) : 0 ≤ bt f Q s :=
  Finset.sum_nonneg (fun x _ => by have := A_le f Q s x; linarith)

lemma t_nonneg : 0 ≤ t f Q :=
  Finset.sum_nonneg (fun x _ => by have := m_le_p f Q x; linarith)

lemma R_nonneg (x : α) : 0 ≤ R f Q x := by
  unfold R; split_ifs with h
  · exact q_nonneg Q x
  · exact div_nonneg (by have := m_le_q f Q x; linarith) (t_nonneg f Q)

lemma sum_R [Nonempty β] : ∑ x, R f Q x = 1 := by
  unfold R; split_ifs with h
  · exact sum_q Q
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_q]
    have ht : t f Q = 1 - ∑ x, m f Q x := by
      unfold t; rw [Finset.sum_sub_distrib, sum_p]
    rw [← ht]; exact div_self h

lemma qs_nonneg (s : Finset β) (x : α) : 0 ≤ qs f Q s x :=
  add_nonneg (A_nonneg f Q s x) (mul_nonneg (bt_nonneg f Q s) (R_nonneg f Q x))

lemma sum_qs [Nonempty β] (s : Finset β) (hs : s.Nonempty) : ∑ x, qs f Q s x = 1 := by
  unfold qs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_R, mul_one]
  unfold bt
  rw [Finset.sum_sub_distrib, sum_ps f s hs]
  ring

lemma tv_s (s : Finset β) : ∑ x, |ps f s x - qs f Q s x| ≤ 2 * bt f Q s := by
  have h1 : ∀ x, |ps f s x - qs f Q s x| ≤ (ps f s x - A f Q s x) + bt f Q s * R f Q x := by
    intro x
    unfold qs
    have ha := A_le f Q s x
    have hb := mul_nonneg (bt_nonneg f Q s) (R_nonneg f Q x)
    rw [abs_le]; constructor <;> linarith
  calc ∑ x, |ps f s x - qs f Q s x|
      ≤ ∑ x, ((ps f s x - A f Q s x) + bt f Q s * R f Q x) := Finset.sum_le_sum (fun x _ => h1 x)
    _ = 2 * bt f Q s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        by_cases hβ : Nonempty β
        · rw [sum_R]; unfold bt; ring
        · have : ∀ x, ps f s x = 0 := fun x => by
            unfold ps; rw [Finset.sum_eq_zero]; intro u; exact absurd ⟨u⟩ hβ
          have hbt : bt f Q s = 0 := by
            unfold bt; refine Finset.sum_eq_zero (fun x _ => ?_); unfold A; rw [this]; ring
          rw [hbt]; simp [A, this]

/-! ### The partition identity -/

variable {𝒮}

lemma cell_sum (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : β, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / Fintype.card β) (u : β) :
    ∑ s, w 𝒮 s * (if u ∈ s then 1 / (s.card : ℝ) else 0) = 1 / (Fintype.card β : ℝ) := by
  obtain ⟨s0, hs0, hu⟩ := hcover u
  rw [Finset.sum_eq_single s0]
  · rw [if_pos hu]; unfold w; rw [hprob s0 hs0]
    have : (s0.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨u, hu⟩).ne'
    field_simp
  · intro s _ hne
    by_cases hs : s ∈ 𝒮.support
    · have hd := hdisj s hs s0 hs0 hne
      have : u ∉ s := fun h => Finset.disjoint_left.1 hd h hu
      rw [if_neg this, mul_zero]
    · have : w 𝒮 s = 0 := by
        unfold w; rw [PMF.mem_support_iff, not_not] at hs; rw [hs]; rfl
      rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ s0) h

lemma mix (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : β, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / Fintype.card β) (x : α) :
    ∑ s, w 𝒮 s * ps f s x = p f x := by
  unfold ps p
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h : f u = x
  · simp_rw [if_pos h]; exact cell_sum hdisj hcover hprob u
  · simp_rw [if_neg h, mul_zero]; simp

lemma sum_w : ∑ s, w 𝒮 s = 1 := pmf_sum 𝒮

lemma sum_wbt [Nonempty β] (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : β, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / Fintype.card β) :
    ∑ s, w 𝒮 s * bt f Q s = t f Q := by
  unfold bt A t
  have : ∀ s, w 𝒮 s * ∑ x, (ps f s x - ps f s x * r f Q x) =
      ∑ x, (1 - r f Q x) * (w 𝒮 s * ps f s x) := fun s => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.mul_sum, mix f hdisj hcover hprob x, ← r_mul f Q x]
  ring

lemma sum_wA (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : β, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / Fintype.card β) (x : α) :
    ∑ s, w 𝒮 s * A f Q s x = m f Q x := by
  unfold A
  have : ∀ s, w 𝒮 s * (ps f s x * r f Q x) = (w 𝒮 s * ps f s x) * r f Q x := fun s => by ring
  simp_rw [this]
  rw [← Finset.sum_mul, mix f hdisj hcover hprob x, mul_comm, r_mul]

lemma wqs_le [Nonempty β] (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : β, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / Fintype.card β)
    (s : Finset β) (x : α) : w 𝒮 s * qs f Q s x ≤ q Q x := by
  have h1 : w 𝒮 s * A f Q s x ≤ m f Q x := by
    rw [← sum_wA f Q hdisj hcover hprob x]
    exact Finset.single_le_sum (f := fun s => w 𝒮 s * A f Q s x)
      (fun s _ => mul_nonneg (w_nonneg 𝒮 s) (A_nonneg f Q s x)) (Finset.mem_univ s)
  have h2 : w 𝒮 s * bt f Q s ≤ t f Q := by
    rw [← sum_wbt f Q hdisj hcover hprob]
    exact Finset.single_le_sum (f := fun s => w 𝒮 s * bt f Q s)
      (fun s _ => mul_nonneg (w_nonneg 𝒮 s) (bt_nonneg f Q s)) (Finset.mem_univ s)
  have h0 : 0 ≤ w 𝒮 s * bt f Q s := mul_nonneg (w_nonneg 𝒮 s) (bt_nonneg f Q s)
  unfold qs
  rw [mul_add]
  have hR := R_nonneg f Q x
  by_cases ht : t f Q = 0
  · have : w 𝒮 s * bt f Q s = 0 := le_antisymm (ht ▸ h2) h0
    have : w 𝒮 s * (bt f Q s * R f Q x) = 0 := by rw [← mul_assoc, this, zero_mul]
    rw [this]; linarith [m_le_q f Q x]
  · have htp : 0 < t f Q := lt_of_le_of_ne (t_nonneg f Q) (Ne.symm ht)
    have hRe : R f Q x = (q Q x - m f Q x) / t f Q := by unfold R; rw [if_neg ht]
    have : w 𝒮 s * (bt f Q s * R f Q x) ≤ q Q x - m f Q x := by
      rw [← mul_assoc]
      calc w 𝒮 s * bt f Q s * R f Q x ≤ t f Q * R f Q x :=
            mul_le_mul_of_nonneg_right h2 hR
        _ = q Q x - m f Q x := by rw [hRe]; field_simp
    linarith

lemma t_eq [Nonempty β] : 2 * t f Q = ∑ x, |p f x - q Q x| := by
  have : ∀ x, |p f x - q Q x| = p f x + q Q x - 2 * m f Q x := fun x => by
    unfold m
    rcases le_total (p f x) (q Q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [this]
  unfold t
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_p, sum_q,
    ← Finset.mul_sum]
  ring


lemma card_cube (N : ℕ) : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by simp [ZMod.card]

theorem main (n k ℓ : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (f : (Fin (k + ℓ) → ZMod 2) → (Fin n → ZMod 2))
    (hX : SmoothMinEntropyGE ε (source f) k)
    (𝒮 : PMF (Finset (Fin (k + ℓ) → ZMod 2)))
    (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : Fin (k + ℓ) → ZMod 2, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / 2 ^ (k + ℓ)) :
    1 - δ ≤ prob 𝒮 (fun S =>
      SmoothMinEntropyGE (ε / δ) ((unifOn S).map f) (Real.logb 2 S.card - ℓ)) := by
  obtain ⟨Q, hQ, hTV⟩ := hX
  have hcard : (Fintype.card (Fin (k + ℓ) → ZMod 2) : ℝ) = 2 ^ (k + ℓ) := by
    rw [card_cube]; push_cast; rfl
  have hprob' : ∀ s ∈ 𝒮.support, (𝒮 s).toReal =
      (s.card : ℝ) / Fintype.card (Fin (k + ℓ) → ZMod 2) := fun s hs => by
    rw [hcard]; exact hprob s hs
  -- the source law
  have hsrc : ∀ x, ((source f) x).toReal = p f x := fun x => by
    unfold source unif
    rw [map_toReal]; unfold p
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs
    · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]; simp
    · rfl
  have ht : t f Q ≤ ε := by
    have h2 := t_eq f Q
    unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist at hTV
    simp_rw [hsrc] at hTV
    unfold q at h2
    linarith
  have ht0 := t_nonneg f Q
  -- the min-entropy bound on Q
  have hqk : ∀ x, q Q x ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    intro x
    have hM := pmf_pos_sup Q
    unfold SSNonExt.minEntropy at hQ
    have hle : Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty fun x => (Q x).toReal) ≤
        -(k : ℝ) := by linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) hM] at hle
    exact le_trans (Finset.le_sup' (fun x => (Q x).toReal) (Finset.mem_univ x)) hle
  -- good cells
  have hgood : ∀ s, w 𝒮 s ≠ 0 → bt f Q s ≤ ε / δ →
      SmoothMinEntropyGE (ε / δ) ((unifOn s).map f) (Real.logb 2 s.card - ℓ) := by
    intro s hw hb
    have hsupp : s ∈ 𝒮.support := by
      rw [PMF.mem_support_iff]; intro h; apply hw; unfold w; rw [h]; rfl
    have hws : w 𝒮 s = (s.card : ℝ) / 2 ^ (k + ℓ) := hprob s hsupp
    have hsc : (0 : ℝ) < s.card := by
      rcases (w_nonneg 𝒮 s).lt_or_eq with h | h
      · rw [hws] at h
        exact (div_pos_iff_of_pos_right (by positivity)).1 h
      · exact absurd h.symm hw
    have hs : s.Nonempty := Finset.card_pos.1 (by exact_mod_cast hsc)
    have hsum : ∑ x, ENNReal.ofReal (qs f Q s x) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => qs_nonneg f Q s x), sum_qs f Q s hs]
      simp
    let Q' : PMF (Fin n → ZMod 2) := PMF.ofFintype (fun x => ENNReal.ofReal (qs f Q s x)) hsum
    have hQ' : ∀ x, (Q' x).toReal = qs f Q s x := fun x => by
      simp only [Q', PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (qs_nonneg f Q s x)
    have hps : ∀ x, (((unifOn s).map f) x).toReal = ps f s x := fun x => by
      unfold unifOn; rw [dif_pos hs, map_toReal]; unfold ps
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs <;> simp [PMF.uniformOfFinset_apply, *]
    refine ⟨Q', ?_, ?_⟩
    · -- min-entropy
      have hbd : ∀ x, (Q' x).toReal ≤ (2 : ℝ) ^ ℓ / s.card := by
        intro x
        rw [hQ']
        have h1 := wqs_le f Q hdisj hcover hprob' s x
        rw [hws] at h1
        have h2 := le_trans h1 (hqk x)
        rw [le_div_iff₀ hsc]
        have e : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        rw [e, pow_add] at h2
        have hk : (0 : ℝ) < 2 ^ k := by positivity
        have hl : (0 : ℝ) < 2 ^ ℓ := by positivity
        have h3 : s.card * qs f Q s x / (2 ^ k * 2 ^ ℓ) ≤ (2 ^ k)⁻¹ := by
          rw [div_mul_eq_mul_div] at h2
          calc s.card * qs f Q s x / (2 ^ k * 2 ^ ℓ) = ↑s.card / (2 ^ k * 2 ^ ℓ) * qs f Q s x := by
                ring
            _ ≤ (2 ^ k)⁻¹ := by
                rw [div_mul_eq_mul_div] ; exact h2
        rw [div_le_iff₀ (by positivity)] at h3
        have : (2 ^ k)⁻¹ * (2 ^ k * 2 ^ ℓ) = (2 : ℝ) ^ ℓ := by field_simp
        nlinarith
      have hM := pmf_pos_sup Q'
      have hMle : (Finset.univ.sup' Finset.univ_nonempty fun x => (Q' x).toReal) ≤
          (2 : ℝ) ^ ℓ / s.card := Finset.sup'_le _ _ (fun x _ => hbd x)
      unfold SSNonExt.minEntropy
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM hMle
      rw [Real.logb_div (by positivity) hsc.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        at hlog
      linarith
    · -- distance
      unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
      simp_rw [hps, hQ']
      have := tv_s f Q s
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
  -- Markov
  let bad : Finset (Fin (k + ℓ) → ZMod 2) → Prop := fun s => w 𝒮 s ≠ 0 ∧ ε / δ < bt f Q s
  have hsumwbt := sum_wbt f Q hdisj hcover hprob'
  have hbad : ∑ s, (if bad s then w 𝒮 s else 0) ≤ δ := by
    rcases (le_trans ht0 ht).lt_or_eq with hε | hε
    · have h1 : ∀ s, (if bad s then w 𝒮 s else 0) * ε ≤ δ * (w 𝒮 s * bt f Q s) := by
        intro s
        split_ifs with h
        · have := h.2
          rw [div_lt_iff₀ hδ] at this
          have hw := w_nonneg 𝒮 s
          nlinarith [mul_le_mul_of_nonneg_left this.le hw]
        · rw [zero_mul]; exact mul_nonneg hδ.le (mul_nonneg (w_nonneg 𝒮 s) (bt_nonneg f Q s))
      have h2 := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => h1 s)
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsumwbt] at h2
      have : (∑ s, (if bad s then w 𝒮 s else 0)) * ε ≤ δ * ε := by nlinarith
      exact le_of_mul_le_mul_right this hε
    · refine le_trans (le_of_eq (Finset.sum_eq_zero (fun s _ => ?_))) hδ.le
      rw [if_neg]
      rintro ⟨hw, hb⟩
      rw [← hε, zero_div] at hb
      have hwp : 0 < w 𝒮 s := lt_of_le_of_ne (w_nonneg 𝒮 s) (Ne.symm hw)
      have : w 𝒮 s * bt f Q s ≤ t f Q := by
        rw [← hsumwbt]
        exact Finset.single_le_sum (f := fun s => w 𝒮 s * bt f Q s)
          (fun s _ => mul_nonneg (w_nonneg 𝒮 s) (bt_nonneg f Q s)) (Finset.mem_univ s)
      have : 0 < w 𝒮 s * bt f Q s := mul_pos hwp hb
      linarith
  rw [prob_eq]
  have hsplit : ∑ s, w 𝒮 s =
      ∑ s, (if bad s then w 𝒮 s else 0) + ∑ s, (if bad s then 0 else w 𝒮 s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs <;> ring
  have hle : ∑ s, (if bad s then 0 else w 𝒮 s) ≤ ∑ s, (if SmoothMinEntropyGE (ε / δ)
      ((unifOn s).map f) (Real.logb 2 s.card - ℓ) then (𝒮 s).toReal else 0) := by
    refine Finset.sum_le_sum (fun s _ => ?_)
    have hr0 : 0 ≤ (if SmoothMinEntropyGE (ε / δ) ((unifOn s).map f) (Real.logb 2 s.card - ℓ)
        then (𝒮 s).toReal else 0) := by split_ifs <;> simp [ENNReal.toReal_nonneg]
    by_cases hb : bad s
    · rw [if_pos hb]; exact hr0
    · rw [if_neg hb]
      by_cases hw : w 𝒮 s = 0
      · rw [hw]; exact hr0
      · rw [if_pos (hgood s hw (not_lt.1 (fun h => hb ⟨hw, h⟩)))]
        exact le_refl _
  rw [sum_w] at hsplit
  linarith

end Q418
end QuadExt.Main

end

open QuadExt.Main in
theorem solution (n k ℓ : ℕ) (ε δ : ℝ) (hδ : 0 < δ)
    (f : (Fin (k + ℓ) → ZMod 2) → (Fin n → ZMod 2))
    (hX : SmoothMinEntropyGE ε (source f) k)
    (𝒮 : PMF (Finset (Fin (k + ℓ) → ZMod 2)))
    (hdisj : ∀ s ∈ 𝒮.support, ∀ s' ∈ 𝒮.support, s ≠ s' → Disjoint s s')
    (hcover : ∀ x : Fin (k + ℓ) → ZMod 2, ∃ s ∈ 𝒮.support, x ∈ s)
    (hprob : ∀ s ∈ 𝒮.support, (𝒮 s).toReal = (s.card : ℝ) / 2 ^ (k + ℓ)) :
    1 - δ ≤ prob 𝒮 (fun S =>
      SmoothMinEntropyGE (ε / δ) ((unifOn S).map f) (Real.logb 2 S.card - ℓ)) :=
  Q418.main n k ℓ ε δ hδ f hX 𝒮 hdisj hcover hprob
