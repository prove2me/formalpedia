-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobOpsPf.translate_memLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:52.166099+00:00
-- url     : https://prove2.me/submissions/e427ace7-d176-4d4f-aaf9-8eadccfdbad1

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_b2.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordL2LaplacianBound
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Theorems.hex_97.hex_eb.Thm_GlobalTheory_CompanionTheory_SobOpsPf_Rd_translate
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_CompanionTheory_SobOpsPf_val_mem
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_Rd
import Theorems.hex_05.hex_1b.Thm_GlobalTheory_CompanionTheory_SobOpsPf_memLp_translate
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_d9.hex_aa.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_gel
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_smul
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_2a.hex_1c.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_comp_clm
import Theorems.hex_6d.hex_23.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_post
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_CompanionTheory_RCalc_gel_contDiffOn
import Theorems.hex_76.hex_af.Thm_GlobalTheory_CompanionTheory_RCalc_gel_post
import Theorems.hex_99.hex_64.Thm_GlobalTheory_CompanionTheory_RCalc_gel_right
import Theorems.hex_8b.hex_a1.Thm_GlobalTheory_CompanionTheory_RCalc_mapsTo_mulR
import Theorems.hex_a7.hex_f1.Thm_GlobalTheory_CompanionTheory_SobSecK_Rd_sum_cf
import Theorems.hex_86.hex_7e.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_append
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_congr
import Theorems.hex_91.hex_52.Thm_GlobalTheory_CompanionTheory_SobSecK_Rw_smooth
import Theorems.hex_5e.hex_b4.Thm_GlobalTheory_CompanionTheory_WaveAll_Rd_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobOpsPf
open GlobalTheory.CompanionTheory.RCalc (Rd_congr Rd_add Rd_smul Rd_contDiffOn differentiableAt_of_smooth gel_contDiffOn Rd_gel gel_right
  gel_post fderiv_comp_clm fderiv_post mulR mapsTo_mulR)
open GlobalTheory.CompanionTheory.SobSecK (Rw_congr Rw_smooth Rw_append Rd_sum_cf)
variable {n : ℕ}
variable [MeasurableSpace (G n)] {μ : Measure (G n)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [BorelSpace (G n)] [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.SobOpsPf
theorem _root_.solution (hU : Unimod) (h : G n) (w : List (Bool × Fin n × Fin n)) :
    ∀ F : Mat n → V, Sob μ F → MemLp (fun y : G n => Rw w (fun z => F (z * h.val)) y.val) 2 μ := by
  induction w using List.reverseRecOn with
  | nil => exact fun F hF => memLp_translate hU h (hF.2 [])
  | append_singleton w p ih =>
    intro F hF
    rw [← Rw_append [p] w]
    have e : Set.EqOn (Rw [p] fun z => F (z * h.val)) (fun z => Rd (h.val⁻¹ * bs p * h.val) F (z * h.val)) (GLs n) :=
      fun g hg => Rd_translate (bs p) (val_mem h) hF.1 hg
    exact MemLp.ae_eq (ae_of_all _ fun y => (Rw_congr w e (val_mem y)).symm) (ih _ (sob_Rd _ hF))
end GlobalTheory.CompanionTheory.SobOpsPf
