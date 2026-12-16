-- Prove2me | Theorems.hex_27.hex_73.Thm_GlobalTheory_DblSiegelX_actB_zs
-- name    : GlobalTheory.DblSiegelX.actB_zs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:52.058462+00:00
-- url     : https://prove2.me/theorems/2773f5ff-ed3d-54c7-8949-61d52c21b945
-- title:
--   Dbl Siegel X: act B zs
-- statement:
--   The Dbl Siegel X construction uses the act B zs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairRestrictionThird.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairRestrictionThird.lean#L22-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionAltBis
import Definitions.hex_3e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairVacuumStatement
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivarianceStatement
import Definitions.hex_17.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicGLMulVecHaarEqModulusDetStatement
import Definitions.hex_fa.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionThird
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblSiegelX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblSiegelX.actB_zs {n n₁ d : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (AE F E)} (H : Plane E n n₁)
    (p : UG (cA σ) J) (t : GL (Fin d) (AE F E))
    (hpt : (p.1.1 : Matrix _ _ (AE F E)) * diagCols (Fin d) = diagCols (Fin d) * t.1) (v : Fin d → AE F E) :
    actB (cA σ) p (zs H v) = zs H ((t : Matrix (Fin d) (Fin d) (AE F E)) *ᵥ v) := by sorry
