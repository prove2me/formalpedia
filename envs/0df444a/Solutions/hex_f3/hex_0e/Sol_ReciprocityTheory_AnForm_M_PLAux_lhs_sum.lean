-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.lhs_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:43:12.984134+00:00
-- url     : https://prove2.me/submissions/275ff74c-3784-43ef-818c-83d012da2328

import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
import Theorems.hex_ec.hex_f5.Thm_ReciprocityTheory_AnForm_A_hessC_add
import Theorems.hex_78.hex_43.Thm_ReciprocityTheory_AnForm_A_mdisc_cons_smul_add
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ)
    (hℓ : ∀ Φ' : Fin (e + 1) → LocPot X, (∀ i, IsPotential A (Φ' i)) →
      MIntegrable A Φ' (logNormSec L s))
    (Φ : Fin e → LocPot X) (hΦ : ∀ k, IsPotential A (Φ k)) {ι : Type} (t : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ j, A.Smooth (f j)) :
    mInt A (Fin.cons (LocPot.ofFun fun p => ∑ j ∈ t, f j p) Φ) (logNormSec L s) =
      ∑ j ∈ t, mInt A (Fin.cons (LocPot.ofFun (f j)) Φ) (logNormSec L s) := by
  classical
  have hdens : ∀ (j' : Fin A.n) (y : Fin (e + 1) → ℂ), y ∈ (A.chart j').target →
      locDens A (Fin.cons (LocPot.ofFun fun p => ∑ j ∈ t, f j p) Φ) j' y =
        ∑ j ∈ t, locDens A (Fin.cons (LocPot.ofFun (f j)) Φ) j' y := by
    intro j' y hy
    let ψs : Fin e → (Fin (e + 1) → ℂ) → ℝ :=
      fun i y' => (Φ i).φ ((A.chart j').symm y) ((A.chart j').symm y')
    have hfam : ∀ u : X → ℝ, (fun i y' => ((Fin.cons (LocPot.ofFun u) Φ : Fin (e + 1) → LocPot X) i).φ
        ((A.chart j').symm y) ((A.chart j').symm y')) = Fin.cons (u ∘ (A.chart j').symm) ψs := by
      intro u
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    have hmem : (A.chart j').target ∩ (A.chart j').symm ⁻¹' Set.univ ∈ nhds y := by
      simpa using (A.chart j').open_target.mem_nhds hy
    have hsmooth : ∀ j, ContDiffAt ℝ 2 (f j ∘ (A.chart j').symm) y := fun j => by
      have h := ((hf j) j').contDiffAt hmem
      have hle : (2 : WithTop ℕ∞) ≤ ∞ := by
        first
          | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
          | exact WithTop.coe_le_coe.2 le_top
          | (norm_num; done)
          | (simp; done)
      exact h.of_le hle
    have key : ∀ F G : (Fin (e + 1) → ℂ) → ℝ, ContDiffAt ℝ 2 F y → ContDiffAt ℝ 2 G y →
        maDens (Fin.cons (fun w => F w + G w) ψs) y =
          maDens (Fin.cons F ψs) y + maDens (Fin.cons G ψs) y := by
      intro F G hF hG
      unfold maDens
      have e1 : ∀ H : (Fin (e + 1) → ℂ) → ℝ,
          (fun k => hessC ((Fin.cons H ψs : Fin (e + 1) → (Fin (e + 1) → ℂ) → ℝ) k) y) =
            Fin.cons (hessC H y) (fun k => hessC (ψs k) y) := by
        intro H
        funext k
        refine Fin.cases ?_ (fun k => ?_) k <;> rfl
      rw [e1, e1, e1, ReciprocityTheory.AnForm.A.hessC_add F G y hF hG]
      have h := ReciprocityTheory.AnForm.A.mdisc_cons_smul_add 1 1 (hessC F y) (hessC G y) (fun k => hessC (ψs k) y)
      simp only [one_smul, one_mul] at h
      rw [h, Complex.add_re]
      ring
    have key0 : maDens (Fin.cons (fun _ => (0 : ℝ)) ψs) y = 0 := by
      have h := key (fun _ => 0) (fun _ => 0) contDiffAt_const contDiffAt_const
      simp only [add_zero] at h
      linarith
    simp only [locDens, hfam]
    induction t using Finset.induction_on with
    | empty =>
      have h0 : ((fun p => ∑ i ∈ (∅ : Finset ι), f i p) ∘ (A.chart j').symm) = fun _ => (0 : ℝ) := by
        funext w
        simp
      rw [h0, Finset.sum_empty, key0]
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      have e2 : ((fun p => ∑ i ∈ insert j t, f i p) ∘ (A.chart j').symm) =
          fun w => (f j ∘ (A.chart j').symm) w + ((fun p => ∑ i ∈ t, f i p) ∘ (A.chart j').symm) w := by
        funext w
        simp [Finset.sum_insert hj]
      have hsum : ContDiffAt ℝ 2 ((fun p => ∑ i ∈ t, f i p) ∘ (A.chart j').symm) y := by
        show ContDiffAt ℝ 2 (fun w => ∑ i ∈ t, (f i ∘ (A.chart j').symm) w) y
        exact ContDiffAt.sum fun i _ => hsmooth i
      rw [e2, key _ _ (hsmooth j) hsum]
  have hint : ∀ j, MIntegrable A (Fin.cons (LocPot.ofFun (f j)) Φ) (logNormSec L s) := fun j =>
    hℓ _ (fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact isPotential_ofFun A (f j) (hf j)
      · exact hΦ i)
  unfold mInt
  split_ifs with hP
  · unfold integralWith
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← integral_finset_sum t (fun j _ => integrableOn_weight A hP.some _ _ (hint j) j')]
    have heq : Set.EqOn
        (fun y => hP.some.χ j' ((A.chart j').symm y) * logNormSec L s ((A.chart j').symm y) *
          locDens A (Fin.cons (LocPot.ofFun fun p => ∑ j ∈ t, f j p) Φ) j' y)
        (fun y => ∑ j ∈ t, hP.some.χ j' ((A.chart j').symm y) * logNormSec L s ((A.chart j').symm y) *
          locDens A (Fin.cons (LocPot.ofFun (f j)) Φ) j' y) (A.chart j').target := by
      intro y hy
      simp only
      rw [hdens j' y hy, Finset.mul_sum]
    first
      | exact setIntegral_congr_fun (A.chart j').open_target.measurableSet heq
      | exact setIntegral_congr (A.chart j').open_target.measurableSet heq
  · simp
end ReciprocityTheory.AnForm.M.PLAux
