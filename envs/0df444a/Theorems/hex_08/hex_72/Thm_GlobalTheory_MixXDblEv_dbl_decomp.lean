-- Prove2me | Theorems.hex_08.hex_72.Thm_GlobalTheory_MixXDblEv_dbl_decomp
-- name    : GlobalTheory.MixXDblEv.dbl_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:58.140185+00:00
-- url     : https://prove2.me/theorems/0872e215-5896-5788-ab52-2911275d53dd
-- title:
--   Mix XDbl Ev: dbl decomp
-- statement:
--   The Mix XDbl Ev construction uses the dbl decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawLeftRestrictionLevi.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawLeftRestrictionLevi.lean#L66-L74

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUnique
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_35.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionUnipotentStatement
import Definitions.hex_1e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionLevi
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXDblEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁}

theorem GlobalTheory.MixXDblEv.dbl_decomp (H : Plane E n n₁) (w : Matrix (Fin d) (Fin n₁ ⊕ Fin n₁) (AE F E)) (z₁ z₂ : Fin d → AE F E) :
    w * (dblEmb (F := F) H.ι)ᵀ + (Matrix.vecMulVec z₁ (Sum.elim (incV F H.x) (0 : Fin n → AE F E)) +
      Matrix.vecMulVec z₂ (Sum.elim (0 : Fin n → AE F E) (incV F H.x))) =
    Matrix.fromCols (w.toCols₁ * (incM F H.ι)ᵀ + Matrix.vecMulVec z₁ (incV F H.x))
      (w.toCols₂ * (incM F H.ι)ᵀ + Matrix.vecMulVec z₂ (incV F H.x)) := by sorry
