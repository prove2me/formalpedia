-- Prove2me | solution 1 for LeblSCV.Germs.holomorphic_of_geometrically_unique_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:38:21.002987+00:00
-- url     : https://prove2.me/submissions/130d4fc4-171c-4893-9aca-91705825808b

import Mathlib
import Theorems.hex_86.hex_94.Thm_LeblSCV_Germs_weierstrass_preparation
open LeblSCV.Germs Set Filter Topology Polynomial
private lemma pos_order {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hn : ∀ᶠ w in 𝓝[≠] 0, f w ≠ 0) : ∃ k : ℕ, 1 ≤ k ∧ orderOfVanishing f 0 = k := by
  have nt : analyticOrderAt f 0 ≠ ⊤ := by
    intro h; have both := hn.and ((analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds); obtain ⟨w,a,b⟩ := both.exists; exact a b
  let k := (analyticOrderAt f 0).toNat
  have eq : analyticOrderAt f 0 = (k:ℕ∞) := (ENat.coe_toNat nt).symm
  obtain ⟨van,non⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp eq
  have e (j : ℕ) : iteratedFDeriv ℂ j f 0 = 0 ↔ iteratedDeriv j f 0 = 0 := by rw [← norm_eq_zero (a:=iteratedFDeriv ℂ j f 0),norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_eq_zero]
  refine ⟨k,?_,le_antisymm (iInf_le_of_le k (iInf_le _ (fun h => non ((e k).mp h)))) ?_⟩
  · by_contra! h; have h' : k=0 := by omega
    simp [h',h0] at non
  · apply le_iInf; intro j; apply le_iInf; intro hj; exact_mod_cast (le_of_not_gt (fun h => hj ((e j).mpr (van j h))))

private lemma unique_vieta {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℂ) (a : ℂ) (h : ∀ w : ℂ, w^k + ∑ j, c j * w^(j:ℕ) = 0 → w=a) : c ⟨k-1,by omega⟩ = -(k:ℂ)*a := by
  classical
  let q := ∑ j : Fin k, C (c j) * X^(j:ℕ)
  let p := X^k + q
  have lt : q.degree < k := degree_sum_fin_lt c
  have mon : p.Monic := monic_X_pow_add lt
  have deg : p.natDegree = k := by apply natDegree_eq_of_degree_eq_some; rw [show p.degree = (X^k : Polynomial ℂ).degree from degree_add_eq_left_of_degree_lt (by simpa using lt)]; simp
  have rep : p.roots = Multiset.replicate k a := by
    rw [← deg,(IsAlgClosed.splits p).natDegree_eq_card_roots]; apply Multiset.eq_replicate_card.mpr
    intro w hw; apply h; simpa [p,q,eval_finset_sum] using (mem_roots mon.ne_zero).mp hw
  have nx := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic mon
  rw [nextCoeff_of_natDegree_pos (by omega),deg,rep] at nx
  let j : Fin k := ⟨k-1,by omega⟩
  have cf : p.coeff (k-1) = c j := by
    have neq : k-1 ≠ k := by omega
    simp only [p,q,coeff_add,coeff_X_pow,if_neg neq,zero_add,finset_sum_coeff,coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro b _ hb; exact if_neg (fun h => hb (Fin.ext h.symm))
    · simp
  rw [cf] at nx; simpa using nx

theorem solution {d : ℕ} (U : Set (Fin d → ℂ)) (D : Set ℂ) (hU : IsOpen U) (_ : IsConnected U) (hD : IsOpen D) (_ : IsConnected D) (f : (Fin d → ℂ) × ℂ → ℂ) (hf : DifferentiableOn ℂ f (U ×ˢ D)) (α : (Fin d → ℂ) → ℂ) (hα : ∀ z ∈ U, α z ∈ D ∧ f (z,α z) = 0 ∧ ∀ w ∈ D, f (z,w) = 0 → w = α z) : DifferentiableOn ℂ α U := by
  classical
  intro x hx
  let p := (x,α x); let W := (fun z => p+z) ⁻¹' (U ×ˢ D); let g := fun z => f (p+z)
  have wo : IsOpen W := (hU.prod hD).preimage (continuous_const.add continuous_id)
  have wp : (0 : (Fin d → ℂ) × ℂ) ∈ W := by simpa [W,p] using (show (x,α x) ∈ U ×ˢ D from ⟨hx,(hα x hx).1⟩)
  have dg : DifferentiableOn ℂ g W := hf.comp (show Differentiable ℂ (fun z => p+z) by fun_prop).differentiableOn (fun _ h => h)
  have gz : g 0 = 0 := by simpa [g,p] using (hα x hx).2.1
  let u := fun w : ℂ => g (0,w)
  have ana : AnalyticAt ℂ u 0 := by
    let S := (fun w : ℂ => ((0:Fin d → ℂ),w)) ⁻¹' W
    have so : IsOpen S := wo.preimage (continuous_const.prodMk continuous_id)
    have du : DifferentiableOn ℂ u S := dg.comp (show Differentiable ℂ (fun w : ℂ => ((0:Fin d → ℂ),w)) by fun_prop).differentiableOn (fun _ h => h)
    exact du.analyticAt (so.mem_nhds wp)
  have nz : ∀ᶠ w in 𝓝[≠] (0:ℂ), u w ≠ 0 := by
    have near : ∀ᶠ w in 𝓝 (0:ℂ), α x+w ∈ D := (show ContinuousAt (fun w : ℂ => α x+w) 0 by fun_prop) (by simpa using hD.mem_nhds (hα x hx).1)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hn; intro eq
    have v : α x + w = α x := (hα x hx).2.2 _ hw (by simpa [u,g,p] using eq)
    exact hn (by simpa using v)
  obtain ⟨k,hk,ord⟩ := pos_order ana gz nz
  obtain ⟨b,s,a,r,_,_,mem,sub,v,c,_,_,wc,fac,roots,_⟩ := weierstrass_preparation W wo wp g dg gz k hk ord
  let P := LeblSCV.Shared.polydisc b s
  let j : Fin k := ⟨k-1,by omega⟩
  have form (t : Fin d → ℂ) (ht : t ∈ P) : α (x+t) = α x - c j t / k := by
    have zD := sub (show (t,0) ∈ P ×ˢ Metric.ball a r from ⟨ht,mem.2⟩)
    have xt : x+t ∈ U := zD.1
    have h := unique_vieta hk (fun i => c i t) (α (x+t)-α x) (by
      intro w eq; have root : weierstrassPolyFun c (t,w) = 0 := eq
      have inside := roots t ht w root
      have hw := fac (t,w) ⟨ht,inside⟩
      rw [root,mul_zero] at hw
      have e := (hα _ xt).2.2 (α x+w) (sub (show (t,w) ∈ P ×ˢ Metric.ball a r from ⟨ht,inside⟩)).2 hw
      linear_combination e)
    change c j t = _ at h
    have kn : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [kn]; linear_combination h
  let shift := fun y : Fin d → ℂ => y-x
  have d0 : DifferentiableAt ℂ (c j) (shift x) := by simp only [shift,sub_self]; exact (wc.2.2 j).1.differentiableAt (wc.1.mem_nhds wc.2.1)
  have ds : DifferentiableAt ℂ shift x := differentiableAt_id.sub_const x
  have dc := d0.comp x ds
  have co : DifferentiableAt ℂ (fun y => α x - c j (y-x) / k) x := by
    simp only [div_eq_mul_inv]; exact (differentiableAt_const (α x)).sub (dc.mul (differentiableAt_const _))
  apply DifferentiableAt.differentiableWithinAt; apply co.congr_of_eventuallyEq
  have near : ∀ᶠ y in 𝓝 x, y-x ∈ P := (continuous_id.sub continuous_const).continuousAt (by simpa using wc.1.mem_nhds wc.2.1)
  filter_upwards [near] with y hy; simpa [add_sub_cancel] using form (y-x) hy
