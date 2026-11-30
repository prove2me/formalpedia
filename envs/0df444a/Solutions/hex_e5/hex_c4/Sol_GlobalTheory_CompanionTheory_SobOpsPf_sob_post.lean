-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobOpsPf.sob_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:31:19.270632+00:00
-- url     : https://prove2.me/submissions/d18529a6-5eba-45b9-8b8d-aaf383be526a

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_b2.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordL2LaplacianBound
import Definitions.hex_55.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoSmul
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Theorems.hex_30.hex_41.Thm_GlobalTheory_CompanionTheory_SobOpsPf_post_smooth
import Theorems.hex_bc.hex_33.Thm_GlobalTheory_CompanionTheory_SobOpsPf_Rw_post
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_CompanionTheory_SobOpsPf_val_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
namespace GlobalTheory.CompanionTheory.SobOpsPf
theorem _root_.solution (A : V →L[ℂ] V) {f : Mat n → V} (hf : Sob μ f) : Sob μ (fun y => A (f y)) :=
  ⟨post_smooth A hf.1, fun w => MemLp.ae_eq (ae_of_all _ fun y => (Rw_post w A hf.1 (val_mem y)).symm)
    (A.comp_memLp' (hf.2 w))⟩
end GlobalTheory.CompanionTheory.SobOpsPf
