-- Prove2me | solution 1 for FiniteEnergyPlane.dbarJ_exp_smul_eq_zero_of_liouville
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T21:44:58.207213+00:00
-- url     : https://prove2.me/submissions/0e9a6eea-65bb-4238-8bb0-4e8b30796e4f

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

open Set Metric Filter Topology
open FiniteEnergyPlane

set_option autoImplicit false

namespace NEB_C1

variable {n : ℕ}

def pt (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

lemma dot_j0_anti (u v : V n) : dot (j0 u) v = - dot (j0 v) u := by
  rw [eq_neg_iff_add_eq_zero, dot, dot, ← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun k _ => pt k) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro k _
    simp only [pt, j0]
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) + 1 - 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp
      rw [this]; ring
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) - 1 + 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp; omega
      rw [this]; ring
  · intro k _ _ h
    simp only [pt] at h; split_ifs at h with hk <;> simp only [Fin.ext_iff] at h <;> omega
  · intro k _
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [pt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [pt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega

lemma liouville_self (x : V n) : liouville x x = 0 := by
  have := dot_j0_anti x x
  simp only [liouville, omega0]; linarith

lemma liouville_add (x u v : V n) : liouville x (u + v) = liouville x u + liouville x v := by
  simp [liouville, omega0, dot, mul_add, Finset.sum_add_distrib, add_div]

lemma liouville_smul (x v : V n) (c : ℝ) : liouville x (c • v) = c * liouville x v := by
  simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

lemma liouville_sub (x u v : V n) : liouville x (u - v) = liouville x u - liouville x v := by
  rw [sub_eq_add_neg, liouville_add, show -v = (-1 : ℝ) • v by simp, liouville_smul]; ring

lemma liouvilleCLM_apply (x v : V n) : liouvilleCLM x v = liouville x v := by
  simp [liouvilleCLM, liouville, omega0, dot]
  ring

theorem main (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (a : ℂ → ℝ) (w : ℂ → V n) (z : ℂ)
    (ha : DifferentiableAt ℝ a z) (hw : DifferentiableAt ℝ w z)
    (hwS : ∀ᶠ z' in 𝓝 z, w z' ∈ energySurface H)
    (hs : ds a z = liouville (w z) (dt w z)) (ht : dt a z = -liouville (w z) (ds w z))
    (hJw : J (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z)) :
    JHolomorphic.dbarJ (Jtilde H J) (fun z => Real.exp (2 * a z) • w z) z = 0 := by
  set x := w z with hxdef
  have hxS : x ∈ energySurface H := hwS.self_of_nhds
  have hx1 : H x = 1 := hxS
  obtain ⟨-, hLR, hAR, -⟩ := reeb_spec H hH x hxS
  set E := Real.exp (2 * a z) with hEdef
  have hE : 0 < E := Real.exp_pos _
  set y := E • x with hydef
  -- proj and scale of y
  have hproj : proj H y = x := proj_smul_eq_of_mem_energySurface H hH x hxS E hE
  have hx0 : x ≠ 0 := by
    rintro h0
    have := hH.2.2 x hx1
    rw [h0] at this; simp at this
  have hrE : scaleToS H y * E = 1 := by
    have h := hproj
    rw [proj, hydef, smul_smul] at h
    have h2 : (scaleToS H y * E - 1) • x = 0 := by rw [sub_smul, h, one_smul, sub_self]
    have := (smul_eq_zero.mp h2).resolve_right hx0
    linarith
  set r := scaleToS H y with hrdef
  -- tangency of `w`
  have hHd : DifferentiableAt ℝ H x := hH.1.differentiable (by simp) _
  have hdHw : ∀ v, fderiv ℝ H x (fderiv ℝ w z v) = 0 := by
    intro v
    have hev : (fun ζ => H (w ζ)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := hwS.mono fun ζ hζ => hζ
    have h : fderiv ℝ (fun ζ => H (w ζ)) z = fderiv ℝ (fun _ : ℂ => (1 : ℝ)) z := hev.fderiv_eq
    rw [fderiv_const_apply, show (fun ζ => H (w ζ)) = H ∘ w from rfl, fderiv_comp z hHd hw] at h
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
    simpa using this
  -- derivative of u
  have hd : HasFDerivAt (fun z => Real.exp (2 * a z) • w z)
      (Real.exp (2 * a z) • fderiv ℝ w z +
        (Real.exp (2 * a z) • ((2 : ℝ) • fderiv ℝ a z)).smulRight (w z)) z := by
    have h1 : HasFDerivAt (fun z => 2 * a z) ((2 : ℝ) • fderiv ℝ a z) z := by
      simpa using ha.hasFDerivAt.const_mul (2 : ℝ)
    exact (HasFDerivAt.exp h1).smul hw.hasFDerivAt
  simp only [JHolomorphic.dbarJ, hd.fderiv]
  set ws := fderiv ℝ w z 1 with hwsdef
  set wt := fderiv ℝ w z Complex.I with hwtdef
  set as := fderiv ℝ a z 1 with hasdef
  set at' := fderiv ℝ a z Complex.I with hatdef
  have hs' : as = liouville x wt := hs
  have ht' : at' = -liouville x ws := ht
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [← hEdef, ← hxdef, ← hwsdef, ← hwtdef, ← hasdef, ← hatdef]
  -- the vector u_t and its pieces
  set ut := E • wt + (E * (2 * at')) • x with hutdef
  have hAx : 0 < fderiv ℝ H x x := hH.2.2 x hx1
  have hdHut : fderiv ℝ H x ut = E * (2 * at') * fderiv ℝ H x x := by
    rw [hutdef, map_add, map_smul, map_smul, hdHw, smul_eq_mul, smul_eq_mul]; ring
  have hLut : liouville x ut = E * liouville x wt := by
    rw [hutdef, liouville_add, liouville_smul, liouville_smul, liouville_self]; ring
  -- `π ws` and `π wt` lie in ξ
  have hxi : ∀ v, fderiv ℝ H x v = 0 → IsInXi H x (piXi H x v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [piXi, liouville_sub, liouville_smul, hLR]; ring
    · rw [piXi, map_sub, map_smul, hAR, hv]; simp
  have hJJ : J x (piXi H x wt) = -piXi H x ws := by
    have hJw' : J x (piXi H x ws) = piXi H x wt := hJw
    rw [← hJw']
    exact (hJ.2 x hxS _ _ (hxi ws (hdHw 1)) (hxi ws (hdHw 1))).2.1
  -- evaluate `Jtilde` on `ut`
  have hJt : Jtilde H J y ut = at' • (E • reeb H x) - liouville x wt • ((2 : ℝ) • y) +
      E • J x (piXi H x wt) := by
    have hα : r / (2 * fderiv ℝ H x x) * fderiv ℝ H x ut = at' := by
      rw [hdHut, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (2 * at' * fderiv ℝ H x x) * hrE
    have hβ : r * liouvilleCLM x ut = liouville x wt := by
      rw [liouvilleCLM_apply, hLut]; linear_combination (liouville x wt) * hrE
    have hrinv : r⁻¹ = E := by
      exact inv_eq_of_mul_eq_one_right hrE
    have hζ : ut - at' • ((2 : ℝ) • y) - liouville x wt • (r⁻¹ • reeb H x) =
        E • piXi H x wt := by
      rw [hutdef, hydef, hrinv, piXi, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      module
    simp only [Jtilde, hproj, ← hrdef, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hα, hβ, hζ, map_smul, hrinv]
  have hut_eq : E • wt + (E * (2 * at')) • w z = ut := rfl
  rw [show (Real.exp (2 * a z) • w z) = y from rfl]
  rw [hJt, hJJ, hs', ht', hydef, piXi]
  module

end NEB_C1

open FiniteEnergyPlane

open Filter Topology

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (a : ℂ → ℝ) (w : ℂ → V n) (z : ℂ)
    (ha : DifferentiableAt ℝ a z) (hw : DifferentiableAt ℝ w z)
    (hwS : ∀ᶠ z' in 𝓝 z, w z' ∈ energySurface H)
    (hs : ds a z = liouville (w z) (dt w z)) (ht : dt a z = -liouville (w z) (ds w z))
    (hJw : J (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z)) :
    JHolomorphic.dbarJ (Jtilde H J) (fun z => Real.exp (2 * a z) • w z) z = 0 :=
  NEB_C1.main H hH J hJ a w z ha hw hwS hs ht hJw
