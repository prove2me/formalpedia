-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.deg_le_deg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:09.901044+00:00
-- url     : https://prove2.me/submissions/ea900a0d-c62d-47a9-ba97-2ea2ee3b9363

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Theorems.hex_ea.hex_34.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_exists_append_frame
import Theorems.hex_d9.hex_27.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_log_det_append_le
import Theorems.hex_62.hex_16.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_relIndex_le_of_append
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_e8.hex_42.Thm_ReciprocityTheory_GeometryOfNumbersTheory_arakelovDegree_eq_degreeOfFamily
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h' : HermFam K V') (h : HermFam K V)
    (E' : Submodule (𝓞 K) V') (E : Submodule (𝓞 K) V) (hE' : E'.FG) (hE : E.FG)
    (α : V' →ₗ[K] V) (hα : Function.Injective α) (hαE : ∀ x ∈ E', α x ∈ E)
    (A lam : (K →+* ℂ) → ℝ) (hA : ∀ σ, 0 < A σ) (hlam : ∀ σ, 0 < lam σ)
    (hnorm : ∀ σ (n : ℕ) (v : Fin n → V'),
      (((A σ : ℂ) ^ 2) • h'.gram σ v - h.gram σ (fun i => α (v i))).PosSemidef)
    (w : Fin (latRank K E) → V) (hw : IsFrame K E w) (hwl : ∀ σ i, h.nrm σ (w i) ≤ lam σ) :
    deg h' E' ≤ deg h E + (latRank K E' : ℝ) * meanLog K A +
      ((latRank K E : ℝ) - latRank K E') * meanLog K lam := by
  obtain ⟨v, hv⟩ := exists_isFrame E' hE'
  have hαv : LinearIndependent K (fun i => α (v i)) := hv.2.1.map' α (LinearMap.ker_eq_bot.mpr hα)
  obtain ⟨m, w', hw'w, hu⟩ :=
    HadamardFrameExtension.exists_append_frame (fun i => α (v i)) hαv (fun i => hαE _ (hv.1 i)) w hw
  have hr : latRank K E' + m = latRank K E := hu.card_eq
  have hI := HadamardFrameExtension.relIndex_le_of_append hE α hαE v hv w' hu
  have hI' := IsFrame.relIndex_ne_zero hE' hv
  have hlogI := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hI') (Nat.cast_le (α := ℝ).mpr hI)
  have hdet : ∀ σ : K →+* ℂ, Real.log (h.gram σ (Fin.append (fun i => α (v i)) w')).det.re ≤
      2 * (latRank K E' : ℕ) * Real.log (A σ) + Real.log (h'.gram σ v).det.re +
        2 * m * Real.log (lam σ) := fun σ =>
    HadamardFrameExtension.log_det_append_le h' h α hα σ (A σ) (lam σ) (hA σ) (hlam σ) v hv.2.1 w' hu.2.1 (hnorm σ _ v)
      (fun j => by obtain ⟨i, hi⟩ := hw'w j; rw [hi]; exact hwl σ i)
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hdet σ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [arakelovDegree_eq_degreeOfFamily h' hE' hv, arakelovDegree_eq_degreeOfFamily h hE hu]
  unfold degreeOfFamily meanLog
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [← hr]; push_cast
  rw [div_le_iff₀ hd]
  have e : ∀ X SA SL r' m' : ℝ, (X / finrank ℚ K + r' * (SA / finrank ℚ K) + (r' + m' - r') *
      (SL / finrank ℚ K)) * finrank ℚ K = X + r' * SA + m' * SL := by
    intros; field_simp; ring
  rw [e]
  linarith
end ReciprocityTheory.GeometryOfNumbersTheory
