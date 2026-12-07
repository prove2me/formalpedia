-- Prove2me | Theorems.hex_32.hex_fa.Thm_GlobalTheory_ThK_PlaneCo_LatDec_coefLin_pure
-- name    : GlobalTheory.ThK.PlaneCo.LatDec.coefLin_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:28:20.863884+00:00
-- url     : https://prove2.me/theorems/32faf02c-d6e8-5c0c-9b66-77e1873f93a4
-- title:
--   Lat Dec: coef Lin pure
-- statement:
--   The Lat Dec construction uses the coef Lin pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L17-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransform
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.LatDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneCo.LatDec.coefLin_pure {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (a : AF F) (x : Fin n → E)
    (y : Fin d → E) (k : Fin n₁ ⊕ Fin 2) (l : Fin d₁ ⊕ Fin 2) :
    coefLin H H' (a • incM F (Matrix.vecMulVec x y)) k l =
      a • inclR (F := F) (AF F) ((planeCoef H *ᵥ x) k * (planeCoef H' *ᵥ y) l) := by sorry
