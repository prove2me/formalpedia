-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KK.sp_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:24:31.494857+00:00
-- url     : https://prove2.me/submissions/01f89471-9096-4b2a-8fd0-8b0e9802e9b7

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Theorems.hex_02.hex_3b.Thm_PositivityTheory_SiegelWeilFormula_KK_sp_eq
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
import Theorems.hex_48.hex_0f.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
variable {d}
namespace PositivityTheory.SiegelWeilFormula.KK
theorem _root_.solution (c : AF F) (x y : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    sp d x (c • y) = c * sp d x y := by
  rw [sp_eq, sp_eq, map_smul, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    mul_sub]
end PositivityTheory.SiegelWeilFormula.KK
