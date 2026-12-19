-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_congested_regime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:48.96148+00:00
-- url     : https://prove2.me/submissions/4727d6c2-339a-4322-9b83-221a254b4f43

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_c4.Thm_CarbonPricingTraffic_section_1_2_smith_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (t : N.Path → ℝ → ℝ) (htc : ∀ ip, ContinuousOn (t ip) (Set.Ici 0))
    (htm : ∀ ip, MonotoneOn (t ip) (Set.Ici 0)) (htp : ∀ ip, ∀ s, 0 ≤ s → 0 < t ip s)
    (ℓ : N.Path → ℝ) (hℓ : ∀ ip, 0 < ℓ ip)
    (e : J → ℝ → ℝ) (hec : ∀ j, ContinuousOn (e j) (Set.Ioi 0))
    (hea : ∀ j, AntitoneOn (e j) (Set.Ioi 0)) (price : J → ℝ) (hprice : ∀ j, 0 ≤ price j) :
    let τ : N.Flow → N.Flow := fun x ip => t ip (x ip)
    let g : J → N.Flow → N.Flow := fun j x ip => ℓ ip * e j (ℓ ip / τ x ip)
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip,
      (Inst.pricedCost τ g price x ip - Inst.pricedCost τ g price y ip) * (x ip - y ip)) ∧
    (N.WE τ g price).Nonempty ∧ Convex ℝ (N.WE τ g price) ∧ IsCompact (N.WE τ g price) ∧
    ((∀ ip, StrictMonoOn (t ip) (Set.Ici 0)) → ∃! x, x ∈ N.WE τ g price) := by
  intro τ g
  set F : N.Path → ℝ → ℝ := fun ip s =>
    t ip s + ∑ j, price j * (ℓ ip * e j (ℓ ip / t ip s)) with hF
  have hcF : ∀ x ip, Inst.pricedCost τ g price x ip = F ip (x ip) := fun _ _ => rfl
  have hsum_le : ∀ ip a b, 0 ≤ a → a ≤ b →
      ∑ j, price j * (ℓ ip * e j (ℓ ip / t ip a)) ≤
        ∑ j, price j * (ℓ ip * e j (ℓ ip / t ip b)) := by
    intro ip a b ha hab
    have hta := htp ip a ha
    have htb := htp ip b (ha.trans hab)
    have h1 : t ip a ≤ t ip b := htm ip ha (ha.trans hab) hab
    have h2 : ℓ ip / t ip b ≤ ℓ ip / t ip a := div_le_div_of_nonneg_left (hℓ ip).le hta h1
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : e j (ℓ ip / t ip a) ≤ e j (ℓ ip / t ip b) :=
      hea j (show ℓ ip / t ip b ∈ Set.Ioi 0 from div_pos (hℓ ip) htb)
        (show ℓ ip / t ip a ∈ Set.Ioi 0 from div_pos (hℓ ip) hta) h2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hℓ ip).le) (hprice j)
  have hFm : ∀ ip a b, 0 ≤ a → a ≤ b → F ip a ≤ F ip b := by
    intro ip a b ha hab
    have h1 : t ip a ≤ t ip b := htm ip ha (ha.trans hab) hab
    have := hsum_le ip a b ha hab
    simp only [hF]; linarith
  have hterm : ∀ ip a b, 0 ≤ a → 0 ≤ b → 0 ≤ (F ip a - F ip b) * (a - b) := by
    intro ip a b ha hb
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hFm ip a b ha h]) (by linarith)
    · exact mul_nonneg (by linarith [hFm ip b a hb h]) (by linarith)
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip,
      (Inst.pricedCost τ g price x ip - Inst.pricedCost τ g price y ip) * (x ip - y ip) := by
    intro x hx y hy
    refine Finset.sum_nonneg fun ip _ => ?_
    rw [hcF, hcF]
    exact hterm ip _ _ (hx.1 ip) (hy.1 ip)
  have hτc : ∀ ip, ContinuousOn (fun x : N.Flow => τ x ip) N.feasible := by
    intro ip
    exact (htc ip).comp (continuous_apply ip).continuousOn fun x hx => (hx.1 ip : 0 ≤ x ip)
  have hc : ContinuousOn (Inst.pricedCost τ g price) N.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    show ContinuousOn (fun x => τ x ip + ∑ j, price j * (ℓ ip * e j (ℓ ip / τ x ip))) N.feasible
    refine (hτc ip).add (continuousOn_finset_sum _ fun j _ => ?_)
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine (hec j).comp
      (continuousOn_const.div (hτc ip) fun x hx => (htp ip _ (hx.1 ip)).ne') ?_
    intro x hx
    exact div_pos (hℓ ip) (htp ip _ (hx.1 ip))
  obtain ⟨_, hne, hconv, hcomp, huniq⟩ := section_1_2_smith_monotone N _ hc hmon
  refine ⟨hmon, hne, hconv, hcomp, fun hs => huniq ?_⟩
  intro x hx y hy hxy
  obtain ⟨ip, hip⟩ := Function.ne_iff.1 hxy
  have hFs : ∀ a b, 0 ≤ a → a < b → F ip a < F ip b := by
    intro a b ha hab
    have h1 : t ip a < t ip b := hs ip ha (ha.trans hab.le) hab
    have := hsum_le ip a b ha hab.le
    simp only [hF]; linarith
  refine Finset.sum_pos' (fun k _ => ?_) ⟨ip, Finset.mem_univ _, ?_⟩
  · rw [hcF, hcF]; exact hterm k _ _ (hx.1 k) (hy.1 k)
  · rw [hcF, hcF]
    rcases lt_or_gt_of_ne hip with h | h
    · exact mul_pos_of_neg_of_neg (by linarith [hFs _ _ (hx.1 ip) h]) (by linarith)
    · exact mul_pos (by linarith [hFs _ _ (hy.1 ip) h]) (by linarith)
