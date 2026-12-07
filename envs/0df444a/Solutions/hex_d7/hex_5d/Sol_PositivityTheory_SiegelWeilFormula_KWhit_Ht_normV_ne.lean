-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.Ht.normV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:43.683081+00:00
-- url     : https://prove2.me/submissions/739482ce-93ca-4d89-9b07-08c1723006a8

import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Definitions.hex_cf.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_FinIndex
import Definitions.hex_c9.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_EvLatLatO
import Definitions.hex_a8.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetSqNormEqHermitianBlockFormulaStatement
import Definitions.hex_61.hex_22.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_Height
import Theorems.hex_f1.hex_98.Thm_PositivityTheory_SiegelWeilFormula_KWhit_Ht_normV_eq
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KWhit.Ht
theorem _root_.solution (x : (AE F E)ˣ) (v : HeightOneSpectrum (𝓞 F)) :
    ‖Algebra.norm (v.adicCompletion F) (compFin F E v x.1)‖ ≠ 0 := by
  rw [normV_eq]
  have h := map_mul (GlobalTheory.Doubling.absEv F E v) (GlobalTheory.Doubling.unitFin F E v x) (GlobalTheory.Doubling.unitFin F E v x)⁻¹
  rw [mul_inv_cancel, map_one] at h
  intro h0
  rw [NNReal.coe_eq_zero] at h0
  rw [h0, zero_mul] at h
  exact one_ne_zero h
end PositivityTheory.SiegelWeilFormula.KWhit.Ht
