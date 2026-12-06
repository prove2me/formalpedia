-- Prove2me | solution 1 for CombOpt.Circulation.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:02.155379+00:00
-- url     : https://prove2.me/submissions/02628fe4-ea90-477d-b625-6f4942252101

import Mathlib
import Definitions.hex_5a.hex_90.Def_CombOpt_Circulation_MultiDigraph
import Definitions.hex_19.hex_58.Def_CombOpt_Circulation_IsMaximumFlow
import Definitions.hex_f3.hex_da.Def_CombOpt_Circulation_IsIntegralVector
import Definitions.hex_a4.hex_72.Def_CombOpt_Circulation_IsIntegralBound
import Theorems.hex_b6.hex_28.Thm_CombOpt_Circulation_theorem_3_5
import Theorems.hex_c6.hex_72.Thm_CombOpt_Circulation_theorem_3_15

open scoped ENNReal
open CombOpt.Circulation
open scoped ENNReal

private lemma excess_total {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (x : E → ℝ) : ∑ v, excess G x v = 0 := by
  classical
  have fiber (f : E → V) : ∑ v, ∑ e ∈ Finset.univ.filter (fun e => f e = v), x e = ∑ e, x e := by
    apply Finset.sum_fiberwise_of_maps_to; simp
  simp only [excess,Finset.sum_sub_distrib,fiber,sub_self]

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (u : E → ℝ≥0∞) (r s : V)
    (hu : IsIntegralBound fun e => (u e : EReal)) (hmax : ∃ x, IsMaximumFlow G u r s x) :
    ∃ x, IsMaximumFlow G u r s x ∧ IsIntegralVector x := by
  classical
  obtain ⟨x,hx⟩ := hmax
  have val_eq (y : E → ℝ) (h : IsFeasibleFlow G u r s y) (hr : r = s) : excess G y s = 0 := by
    have hz := excess_total G y
    rwa [Finset.sum_eq_single s (fun j _ hj => h.1 j (hr ▸ hj) hj) (by simp)] at hz
  by_cases same : r = s
  · have hzero : IsFeasibleFlow G u r s 0 := ⟨fun _ _ _ => by simp [excess],fun e => ⟨le_rfl,by simpa using EReal.coe_ennreal_nonneg (u e)⟩⟩
    exact ⟨0,⟨hzero,fun y hy => by rw [val_eq y hy same,val_eq 0 hzero same]⟩,fun e => ⟨0,by simp⟩⟩
  obtain ⟨c,hc,hl⟩ := CombOpt.Circulation.theorem_3_5 G u same ⟨x,hx⟩
  obtain ⟨y,hy,hcy⟩ := hc.1
  have cx : c = (excess G x s : EReal) := le_antisymm (hcy ▸ EReal.coe_le_coe_iff.mpr (hx.2 y hy)) (hc.2 ⟨x,hx.1,rfl⟩)
  obtain ⟨R,_,_,hR⟩ := hl.1
  let B := delta G R
  have fin : (∑ e ∈ B, u e) ≠ ⊤ := by intro eq; change c = ((∑ e ∈ B, u e : ℝ≥0∞) : EReal) at hR; rw [eq,EReal.coe_ennreal_top,cx] at hR; exact EReal.coe_ne_top _ hR
  have edge (e) (he : e ∈ B) : u e ≠ ⊤ := (ENNReal.sum_ne_top.mp fin) e he
  have ints (e) (he : e ∈ B) : ∃ z : ℤ, (u e).toReal = z := by
    obtain ⟨z,hz⟩ := hu e (EReal.coe_ennreal_eq_top_iff.not.mpr (edge e he)) (EReal.coe_ennreal_ne_bot _)
    exact ⟨z,by simpa using congrArg EReal.toReal hz⟩
  have vs : ∃ z : ℤ, excess G x s = z := by
    let k (e : E) := if h : e ∈ B then (ints e h).choose else 0
    refine ⟨∑ e ∈ B, k e,?_⟩
    have h := congrArg EReal.toReal (cx.symm.trans hR)
    change (excess G x s : EReal).toReal = ((∑ e ∈ B, u e : ℝ≥0∞) : EReal).toReal at h
    rw [EReal.toReal_coe,EReal.toReal_coe_ennreal,ENNReal.toReal_sum edge] at h
    rw [h,Int.cast_sum]; exact Finset.sum_congr rfl (fun e he => by simp only [k,dif_pos he]; exact (ints e he).choose_spec)
  obtain ⟨z,hz⟩ := vs
  have total := excess_total G x
  have src : excess G x r = -excess G x s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at total
    rw [Finset.sum_eq_single s (fun j hj hjs => hx.1.1 j (Finset.ne_of_mem_erase hj) hjs) (by simp [Ne.symm same])] at total
    linarith
  have demand : IsIntegralVector (excess G x) := by
    intro v; by_cases es : v = s
    · subst v; exact ⟨z,hz⟩
    · by_cases er : v = r
      · subst v; exact ⟨-z,by simp [src,hz]⟩
      · exact ⟨0,by simp [hx.1.1 v er es]⟩
  let a (e : E) : ℝ := ⌈x e⌉
  have bound (e) : (a e : EReal) ≤ (u e : EReal) := by
    by_cases ht : u e = ⊤
    · simp [ht]
    · obtain ⟨n,hn⟩ := hu e (EReal.coe_ennreal_eq_top_iff.not.mpr ht) (EReal.coe_ennreal_ne_bot _)
      change (u e : EReal) = ((n : ℝ) : EReal) at hn
      rw [hn,EReal.coe_le_coe_iff]; change (⌈x e⌉ : ℝ) ≤ n; exact_mod_cast Int.ceil_le.mpr (EReal.coe_le_coe_iff.mp ((hx.1.2 e).2.trans_eq hn))
  obtain ⟨realLP,intLP⟩ := CombOpt.Circulation.theorem_3_15 G a (fun e => (hx.1.2 e).1.trans (Int.le_ceil _)) (excess G x)
  obtain ⟨y,integral,sol⟩ := (intLP demand (fun e => ⟨⌈x e⌉,rfl⟩)).mpr (realLP.mp ⟨x,fun _ => rfl,fun e => ⟨(hx.1.2 e).1,Int.le_ceil _⟩⟩)
  refine ⟨y,⟨⟨fun v hr hs => (sol.1 v).trans (hx.1.1 v hr hs),fun e => ⟨(sol.2 e).1,(EReal.coe_le_coe_iff.mpr (sol.2 e).2).trans (bound e)⟩⟩,?_⟩,integral⟩
  intro v hv; rw [sol.1 s]; exact hx.2 v hv
