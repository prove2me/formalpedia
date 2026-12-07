-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KC.uW_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:30.195688+00:00
-- url     : https://prove2.me/submissions/6265e726-813b-4aa0-8924-1b2c97fbe57f

import Definitions.hex_f9.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Imports
import Definitions.hex_33.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIntertwine
import Definitions.hex_b8.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ChiWPf
import Theorems.hex_f9.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_KC_sec_spec
import Theorems.hex_f4.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_KC_uW_eq
import Theorems.hex_6d.hex_9e.Thm_PositivityTheory_SiegelWeilFormula_KC_e_mul_e
import Theorems.hex_36.hex_40.Thm_PositivityTheory_SiegelWeilFormula_KC_sec_mul_e
import Theorems.hex_0d.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_KC_e_mul_sec
import Theorems.hex_1e.hex_c6.Thm_PositivityTheory_SiegelWeilFormula_KC_update_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KC
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.KC
theorem _root_.solution (w : InfinitePlace F) (z z' : ℂ) : d.uW w (z * z') = d.uW w z * d.uW w z' := by
  rw [uW_eq, uW_eq, uW_eq, update_mul, (sec_spec d).2.2.2.2, add_mul, mul_add, mul_add, sec_mul_e, e_mul_sec, e_mul_e]
  abel
end PositivityTheory.SiegelWeilFormula.KC
