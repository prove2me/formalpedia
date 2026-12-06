-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.limBd_of_eigStr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:38.887883+00:00
-- url     : https://prove2.me/submissions/f1190af9-6ee4-4042-a09b-bc95f94a053c

import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Theorems.hex_08.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_congr_right
import Theorems.hex_d9.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_self_real
import Theorems.hex_1e.hex_16.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_sum_left
import Theorems.hex_bc.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_sum_right
import Theorems.hex_8a.hex_38.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_eig
import Theorems.hex_6b.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_good_positioned_of_cut
import Theorems.hex_6f.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutBP_letters_of_admissible_word_are_points
import Theorems.hex_f0.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_prod_map_le
import Theorems.hex_e4.hex_50.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_beta_congr
import Theorems.hex_0a.hex_e1.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_ckOn_sum
import Theorems.hex_60.hex_5f.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_sum
import Theorems.hex_42.hex_16.Thm_Formalism_FourierDecayAlt_P_Qb1_ckOn_congr
import Theorems.hex_11.hex_ac.Thm_Formalism_FourierDecayAlt_P_level_zero_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (N : ℕ) (hE : EigStr p nn F Y) : LimBd p nn F Y N := by
  classical
  obtain ⟨A, n, h, ev, hA, hs, hcc, hF, he, hev, horth⟩ := hE
  intro w hw _
  set s : ℂ := M.sgn P p.l0 with hsdef
  have hs1 : ‖s‖ = 1 := by simp [hsdef, M.sgn]
  set c : Fin n → ℂ := fun i => (w.map fun a => s * ev i a.2).prod with hc
  have hFck : B.CkOn ⊤ (B.GV P.k P.r) F :=
    Qb1.ckOn_congr (fun g hg => (hF g hg).symm) (JCx2.sq_ckOn_sum Finset.univ h fun i _ => hs i)
  have hLet := letters_of_admissible_word_are_points hw

  have hRR : p.RR F 0 w [] [] = B.beta p.T.base (fun g => ∑ i, c i • h i g) (fun g => ∑ j, h j g) := by
    unfold KB.Pl.RR
    rw [Formalism.FourierDecayAlt.P.level_zero_holds _ _ _ _ _ _ _ _ _ _ _ hFck (good_positioned_of_cut hw.1)]
    unfold C7.principalHermitianLattice
    rw [JCx2.sq_beta_congr _ (fold_eig s Y h ev hs he hF w hLet)]
    exact beta_congr_right _ hF
  have hBF : B.beta p.T.base F F = B.beta p.T.base (fun g => ∑ i, (1 : ℂ) • h i g) (fun g => ∑ j, h j g) := by
    rw [JCx2.sq_beta_congr _ (F₂ := fun g => ∑ i, (1 : ℂ) • h i g) (fun g hg => by simp [hF g hg]),
      beta_congr_right _ hF]
  have hSum : B.InCC A 5 (fun g => ∑ j, h j g) := JCx2.sq_inCC_sum _ _ fun i _ => hcc i
  have hexp : ∀ d : Fin n → ℂ, B.beta p.T.base (fun g => ∑ i, d i • h i g) (fun g => ∑ j, h j g) =
      ∑ i, d i * B.beta p.T.base (h i) (h i) := by
    intro d
    rw [beta_sum_left p.T.base hA d h hcc hSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [beta_sum_right p.T.base hA h hcc (hcc i), Finset.sum_eq_single i]
    · intro j _ hji
      exact horth i j (Ne.symm hji)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hRR, hBF, hexp, hexp]
  have hcn : ∀ i, ‖c i‖ ≤ TBB.normC nn w := by
    intro i
    unfold TBB.normC
    refine norm_prod_map_le (fun a => s * ev i a.2) (fun l => nn l.2) w fun a ha => ?_
    rw [norm_mul, hs1, one_mul]
    exact hev i a.2 (hLet a ha)
  simp only [one_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨t, ht, hbt⟩ := beta_self_real p.T.base (h i)
  rw [hbt, Complex.re_mul_ofReal, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (hcn i)) ht
