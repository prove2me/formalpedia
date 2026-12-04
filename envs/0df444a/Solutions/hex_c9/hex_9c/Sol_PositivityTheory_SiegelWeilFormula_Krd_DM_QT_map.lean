-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.DM.QT_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:38:19.973401+00:00
-- url     : https://prove2.me/submissions/a3c39960-8a62-4111-aff2-dacc3690f024

import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_a1.hex_8d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneIso
import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Theorems.hex_3c.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_QR_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Krd.DM
theorem _root_.solution (τ : E →+* ℂ) (ε : ℤˣ) : (QR E n ε)ᵀ.map τ = (Qc n ε)ᵀ := by
  rw [Matrix.transpose_map, QR_map]
  rfl
end PositivityTheory.SiegelWeilFormula.Krd.DM
