-- Prove2me | solution 1 for LeblSCV.CR.restriction_holomorphic_isCR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:33:29.25431+00:00
-- url     : https://prove2.me/submissions/1d0a12b6-a33c-4193-8de0-829669f1c47d

import Mathlib
import Definitions.hex_ba.hex_86.Def_LeblSCV_CR_IsRealAnalyticHypersurface
import Definitions.hex_43.hex_22.Def_LeblSCV_CR_IsSmoothCRFunction
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiableOn
open Set Filter Topology Complex LeblSCV.CR
open scoped ContDiff
private noncomputable def coordMap {n} (j : Fin n × Bool) : (Fin n → ℂ) →L[ℝ] ℝ := (if j.2 then imCLM else reCLM).comp (ContinuousLinearMap.proj j.1)
private lemma coord_apply {n} (j : Fin n × Bool) (x : Fin n → ℂ) : coordMap j x = realCoord j x := by rcases j with ⟨i,b⟩; cases b <;> rfl
private noncomputable def others {n} (j : Fin n × Bool) : (Fin n → ℂ) →L[ℝ] ({i : Fin n × Bool // i ≠ j} → ℝ) := ContinuousLinearMap.pi fun i => coordMap i.val
private lemma others_apply {n} (j : Fin n × Bool) (x : Fin n → ℂ) : others j x = otherRealCoords j x := by ext i; exact coord_apply i.val x
private lemma graph_smooth {n} {M : Set (Fin n → ℂ)} (hm : IsRealAnalyticHypersurface M) : IsSmoothHypersurface M := by
  intro p hp; obtain ⟨j,V,W,φ,op,hpV,an,inside,eq⟩ := hm p hp
  have region : MapsTo (others j) V W := by intro x hx; rw [others_apply]; exact inside x hx
  refine ⟨V,fun x => coordMap j x - φ (others j x),op,hpV,(coordMap j).contDiff.contDiffOn.sub (an.2.contDiffOn_of_completeSpace.comp (others j).contDiff.contDiffOn region),?_,?_⟩
  · intro x hx; have d := (an.2 (others j x) (region hx)).differentiableAt.hasFDerivAt.comp x (others j).hasFDerivAt
    have e := ((coordMap j).hasFDerivAt.sub d).fderiv
    intro zero; change fderiv ℝ ((coordMap j : _ → _) - φ ∘ (others j)) x = 0 at zero; rw [e] at zero
    let v : Fin n → ℂ := Pi.single j.1 (if j.2 then I else 1)
    have cv : coordMap j v = 1 := by rcases j with ⟨i,b⟩; cases b <;> simp [v,coordMap]
    have ov : others j v = 0 := by
      ext ⟨⟨k,b⟩,hne⟩; rcases j with ⟨i,a⟩; by_cases hk : k = i
      · subst k; cases a <;> cases b <;> simp_all [others,coordMap,v] <;> exact hne rfl
      · cases a <;> cases b <;> simp [others,coordMap,v,Pi.single_eq_of_ne hk]
    have bad := DFunLike.congr_fun zero v; simp [cv,ov] at bad
  · rw [eq]; ext x; simp [coord_apply,others_apply,sub_eq_zero]

private lemma normal_multiple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {r h : E → ℝ} {p : E} (dr : HasStrictFDerivAt r (fderiv ℝ r p) p) (nz : fderiv ℝ r p ≠ 0) (dh : HasStrictFDerivAt h (fderiv ℝ h p) p) (eq : ∀ᶠ x in 𝓝 p, r x = r p → h x = h p) : ∃ c : ℝ, ∀ v, fderiv ℝ h p v = c * fderiv ℝ r p v := by
  have extr : IsLocalMinOn h {x | r x = r p} p := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds eq,self_mem_nhdsWithin] with x he hx; exact (he hx).ge
  obtain ⟨a,b,ne,e⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl extr) dr dh
  have bn : b ≠ 0 := by intro hb; subst b; simp_all
  refine ⟨-a / b,fun v => ?_⟩; have ev := DFunLike.congr_fun e v; simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.zero_apply] at ev; field_simp; linarith

private lemma cr_at {n} {p : Fin n → ℂ} {r : (Fin n → ℂ) → ℝ} {F G : (Fin n → ℂ) → ℂ} (dr : HasStrictFDerivAt r (fderiv ℝ r p) p) (nz : fderiv ℝ r p ≠ 0) (hf : DifferentiableAt ℂ F p) (dg : DifferentiableAt ℝ G p) (sm : ContDiffAt ℝ ∞ (G-F) p) (agree : ∀ᶠ x in 𝓝 p, r x = r p → (G-F) x = (G-F) p) (a : Fin n → ℂ) (ha : a ∈ antiholTangent r p) : ∑ k, a k * wirtingerZbar G k p = 0 := by
  let T := fderiv ℝ (G-F) p
  have part (L : ℂ →L[ℝ] ℝ) : ∃ c : ℝ, ∀ v, L (T v) = c * fderiv ℝ r p v := by
    have ds := L.hasStrictFDerivAt.comp p (sm.hasStrictFDerivAt (by simp)); obtain ⟨c,e⟩ := normal_multiple dr nz (ds.hasFDerivAt.fderiv ▸ ds) (agree.mono fun x hx h => congrArg L (hx h)); exact ⟨c,fun v => by have t := e v; change fderiv ℝ (fun x => L ((G-F) x)) p v = _ at t; rw [ds.hasFDerivAt.fderiv] at t; exact t⟩
  obtain ⟨u,hu⟩ := part reCLM; obtain ⟨v,hv⟩ := part imCLM
  let C : ℂ := (u:ℂ) + (v:ℂ)*I
  have dt (w) : T w = C * (fderiv ℝ r p w : ℂ) := by apply Complex.ext <;> simp [C,Complex.mul_re,Complex.mul_im,← hu,← hv]
  have de := (dg.hasFDerivAt.sub (hf.hasFDerivAt.restrictScalars ℝ)).fderiv
  have sum (w) : fderiv ℝ G p w = C*(fderiv ℝ r p w : ℂ) + fderiv ℂ F p w := by have := dt w; change fderiv ℝ (G-F) p w = _ at this; rw [de] at this; exact sub_eq_iff_eq_add.mp this
  change ∑ k, a k * wirtingerZbar (fun z => (r z : ℂ)) k p = 0 at ha
  have proj := ofRealCLM.hasFDerivAt.comp p dr.hasFDerivAt
  have per (k : Fin n) : wirtingerZbar G k p = C * wirtingerZbar (fun z => (r z:ℂ)) k p := by
    have vi : (Pi.single k I : Fin n → ℂ) = I • Pi.single k 1 := by ext j; by_cases e : j=k <;> simp [e,Pi.single_eq_of_ne]
    have df (w) : fderiv ℝ (fun z => (r z:ℂ)) p w = ↑(fderiv ℝ r p w) := by change fderiv ℝ (ofRealCLM ∘ r) p w = _; rw [proj.fderiv]; rfl
    simp only [wirtingerZbar,sum,df]; rw [show fderiv ℂ F p (Pi.single k I) = I * fderiv ℂ F p (Pi.single k 1) by rw [vi,map_smul]; rfl]; linear_combination (norm := ring_nf) (fderiv ℂ F p (Pi.single k 1))/2 * Complex.I_sq
  simp_rw [per,← mul_left_comm C]; rw [← Finset.mul_sum,ha,mul_zero]

theorem solution {n : ℕ} (U M : Set (Fin n → ℂ)) (hU : IsOpen U) (hMU : M ⊆ U) (F : (Fin n → ℂ) → ℂ) (hF : DifferentiableOn ℂ F U) : (IsSmoothHypersurface M → IsSmoothCRFunction M F) ∧ (IsRealAnalyticHypersurface M → IsRealAnalyticCRFunction M F) := by
  have ana : AnalyticOnNhd ℝ F U := (GlobalTheory.SCV.analyticOnNhd_of_differentiableOn hU hF).restrictScalars
  have sm : ContDiffOn ℝ ∞ F U := ana.contDiffOn_of_completeSpace
  have smooth (hm : IsSmoothHypersurface M) : IsSmoothCRFunction M F := by
    refine ⟨hm,fun p hp => ⟨U,F,hU,hMU hp,sm,fun _ _ => rfl⟩,?_⟩
    intro p hp V r hr W G op hw sg eq a ha
    have mem := hr.isOpen.mem_nhds hr.mem
    have rp : r p = 0 := (show p ∈ {x | x ∈ V ∧ r x = 0} by rw [← hr.inter_eq]; exact ⟨hp,hr.mem⟩).2
    apply cr_at ((hr.smooth.contDiffAt mem).hasStrictFDerivAt (by simp)) (hr.fderiv_ne_zero p hr.mem) (hF.differentiableAt (hU.mem_nhds (hMU hp))) ((sg.contDiffAt (op.mem_nhds hw)).differentiableAt (by simp)) ((sg.contDiffAt (op.mem_nhds hw)).sub (sm.contDiffAt (hU.mem_nhds (hMU hp)))) _ a ha
    filter_upwards [mem,op.mem_nhds hw] with x hx hxW h; have hxM : x ∈ M ∩ V := by rw [hr.inter_eq]; exact ⟨hx,h.trans rp⟩
    simp only [Pi.sub_apply,eq x ⟨hxM.1,hxW⟩,eq p ⟨hp,hw⟩,sub_self]
  exact ⟨smooth,fun hm => ⟨fun p hp => ⟨U,F,hMU hp,⟨hU,ana⟩,fun _ _ => rfl⟩,smooth (graph_smooth hm)⟩⟩
