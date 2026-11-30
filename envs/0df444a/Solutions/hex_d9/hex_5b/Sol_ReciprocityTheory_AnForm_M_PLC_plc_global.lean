-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLC.plc_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:24.313905+00:00
-- url     : https://prove2.me/submissions/6f3b368a-9698-488b-b134-48acc7a8d399

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_4a.hex_ab.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenSt
import Definitions.hex_cc.hex_c9.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveB
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurve
import Theorems.hex_9b.hex_ba.Thm_ReciprocityTheory_AnForm_M_PLC_plDefect_add
import Theorems.hex_f6.hex_35.Thm_ReciprocityTheory_AnForm_M_PLC_plDefect_zero
import Theorems.hex_bc.hex_b0.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_Compatible_symm__8f72b4d12959
import Theorems.hex_4b.hex_e1.Thm_ReciprocityTheory_AnForm_M_PLC_plc_local
import Theorems.hex_ab.hex_ed.Thm_ReciprocityTheory_AnForm_M_PLC_smooth_mul
import Theorems.hex_d1.hex_6f.Thm_ReciprocityTheory_AnForm_M_PLC_smooth_sum
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_AnForm_M_atlasOfCompat
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.M.PLC
variable {X : Type} [TopologicalSpace X]
namespace ReciprocityTheory.AnForm.M.PLC
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas 1 X) (L : LocPot X)
    (s : X → X → ℂ) {r : ℕ} (m : Fin r → ℕ) (p : Fin r → X)
    (hL : IsPotential A L) (hs : IsSection A L s) (hsnc : IsSNC A L s m (fun k => {p k}))
    (v : X → ℝ) (hv : A.Smooth v) :
    mInt A ![LocPot.ofFun v] (logNormSec L s) = ∑ k, (m k : ℝ) * v (p k) - mInt A ![L] v := by
  classical
  choose ψ hψ hxψ hloc using fun x => plc_local A L s m p hL hs hsnc x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (ψ x).source)
    (fun x => (ψ x).open_source) (fun x _ => Set.mem_iUnion.2 ⟨x, hxψ x⟩)
  let F : Fin t.card → OpenPartialHomeomorph X (Fin 1 → ℂ) := fun i => ψ (t.equivFin.symm i)
  obtain ⟨B, hAB, -, hB⟩ := atlasOfCompat A F (fun i => hψ _) (by
    intro x
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨t.equivFin ⟨y, hy⟩, by simpa [F] using hx⟩)
  obtain ⟨P⟩ := existsPartition B
  have hχ : ∀ j, A.Smooth (P.χ j) := fun j =>
    smoothOn_of_compatible hAB.symm' isOpen_univ (P.smooth j)
  have hpiece : ∀ j, plDefect A L s m p (fun z => P.χ j z * v z) = 0 := by
    intro j
    obtain ⟨i, hi⟩ := hB j
    have hsub : tsupport (P.χ j) ⊆ (ψ (t.equivFin.symm i)).source := by
      have := P.tsupport_subset j
      rwa [hi] at this
    have := hloc (t.equivFin.symm i) (fun z => P.χ j z * v z) (smooth_mul A (hχ j) hv)
      (tsupport_mul_subset_left.trans hsub)
    unfold plDefect
    rw [this]
    ring
  have hind : ∀ S : Finset (Fin B.n),
      plDefect A L s m p (fun z => ∑ j ∈ S, P.χ j z * v z) = 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simpa using plDefect_zero A L s m p
    · intro a S ha ih
      have hfun : (fun z => ∑ j ∈ insert a S, P.χ j z * v z) =
          fun z => P.χ a z * v z + ∑ j ∈ S, P.χ j z * v z := by
        funext z
        rw [Finset.sum_insert ha]
      rw [hfun, plDefect_add A L s m p hL hs hsnc (smooth_mul A (hχ a) hv)
        (smooth_sum A S fun j => smooth_mul A (hχ j) hv), hpiece a, ih, add_zero]
  have hv' : (fun z => ∑ j, P.χ j z * v z) = v := by
    funext z
    rw [← Finset.sum_mul, P.sum_eq_one, one_mul]
  have h := hind Finset.univ
  rw [hv'] at h
  unfold plDefect at h
  linarith
end ReciprocityTheory.AnForm.M.PLC
