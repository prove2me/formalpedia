-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kunf.incM_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:36:58.948063+00:00
-- url     : https://prove2.me/submissions/90f6829c-2070-445f-a7ea-322e40969ade

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_bb.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_ContinuousInFrame
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Theorems.hex_94.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_mul__723c414932d5
import Theorems.hex_da.hex_9b.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8
import Theorems.hex_18.hex_3c.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_map_cA
import Theorems.hex_30.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_dbl
import Theorems.hex_b5.hex_72.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_jw
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E}
namespace PositivityTheory.SiegelWeilFormula.kunf
theorem _root_.solution {ε : ℤˣ} (hε : b.1ᵀ * dbl Y.J * b.1.map σ = Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0) :
    (incM F b.1)ᵀ * dbl (incM F Y.J) * (incM F b.1).map (cA σ) = jw n (((ε : ℤ) : AE F E)) := by
  have h := congrArg (incM F) hε
  rw [incM_mul', incM_mul', incM_dbl, ← incM_map_cA] at h
  rw [← incM_transpose', h, show Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0 = jw n ((ε : ℤ) : E) from rfl, incM_jw,
    map_intCast]
end PositivityTheory.SiegelWeilFormula.kunf
