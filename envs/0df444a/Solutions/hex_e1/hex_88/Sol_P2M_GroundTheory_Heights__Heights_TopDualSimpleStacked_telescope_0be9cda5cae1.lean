-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_telescope_0be9cda5cae1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:13.961157+00:00
-- url     : https://prove2.me/submissions/e00a5f84-855a-486f-8a7d-426f9bfa9715

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_eb.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_update_comp_swap_afabadc69cd2
import Theorems.hex_ed.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_mix_mem_20381f338919
import Theorems.hex_72.hex_22.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_mix_succ_89a4fac0221d
import Theorems.hex_e2.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_mix_self_1494bf359753
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.TopDualSimpleStacked
theorem _root_.solution {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
    {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) → ℝ} (hI : IsIntersectionFamily I)
    {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1)) {M N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    (hM : IsSmoothHerm M) (hN : IsSmoothHerm N) :
    I P (n + 1) (fun _ => N) - I P (n + 1) (fun _ => M) =
      ∑ k : Fin (n + 1), (I P (n + 1) (Fin.snoc (rest M N k) N) - I P (n + 1) (Fin.snoc (rest M N k) M)) := by
  have hsm : ∀ (k : ℕ) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι), IsSmoothHerm A → ∀ (j : Fin (n + 1)) (x : Fin (n + 1)),
      IsSmoothHerm (Function.update (mix M N n k) j A x) := by
    intro k A hA j x
    by_cases hx : x = j
    · subst hx; rw [Function.update_self]; exact hA
    · rw [Function.update_of_ne hx]
      rcases mix_mem M N n k x with h | h <;> rw [h]
      · exact hM
      · exact hN
  have hterm : ∀ k : Fin (n + 1),
      I P (n + 1) (mix M N n ((k : ℕ) + 1)) - I P (n + 1) (mix M N n k) =
        I P (n + 1) (Fin.snoc (rest M N k) N) - I P (n + 1) (Fin.snoc (rest M N k) M) := by
    intro k
    have e1 := hI.1 P (n + 1) (Function.update (mix M N n k) k N) (Equiv.swap k (Fin.last n)) hP
      (hsm k N hN k)
    have e2 := hI.1 P (n + 1) (Function.update (mix M N n k) k M) (Equiv.swap k (Fin.last n)) hP
      (hsm k M hM k)
    rw [update_comp_swap] at e1 e2
    have h1 : I P (n + 1) (mix M N n ((k : ℕ) + 1)) = I P (n + 1) (Fin.snoc (rest M N k) N) := by
      rw [mix_succ]
      exact e1.symm
    have h2 : I P (n + 1) (mix M N n k) = I P (n + 1) (Fin.snoc (rest M N k) M) := by
      have h3 : I P (n + 1) (mix M N n k) = I P (n + 1) (Function.update (mix M N n k) k M) := by
        rw [← mix_self]
      rw [h3]
      exact e2.symm
    rw [h1, h2]
  have hN' : mix M N n (n + 1) = fun _ => N := by
    funext j
    simp [mix, j.isLt]
  have hM' : mix M N n 0 = fun _ => M := by
    funext j
    simp [mix]
  rw [← hN', ← hM', ← Finset.sum_range_sub (fun k => I P (n + 1) (mix M N n k)) (n + 1),
    ← Fin.sum_univ_eq_sum_range (fun k => I P (n + 1) (mix M N n (k + 1)) - I P (n + 1) (mix M N n k))]
  exact Finset.sum_congr rfl fun k _ => hterm k
end GroundTheory.Heights₂.Heights.TopDualSimpleStacked
