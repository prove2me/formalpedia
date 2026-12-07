-- Prove2me | Theorems.hex_34.hex_fd.Thm_GlobalTheory_ThK_ZFinDerPol_at_embArch
-- name    : GlobalTheory.ThK.ZFinDerPol.at_embArch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:40.273154+00:00
-- url     : https://prove2.me/theorems/34fd8656-3d01-537e-8c50-4c21ff8db317
-- title:
--   ZFin Der Pol: at emb Arch
-- statement:
--   The ZFin Der Pol construction uses the at emb Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineDerivative.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineDerivative.lean#L48-L64

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinDerPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ZFinDerPol.at_embArch {m : ℕ} (J : Matrix (Fin m) (Fin m) E) {w : InfinitePlace F} (y : GArch σ J w) :
    At (evI F) (((HA.mat (AF F) σ J (embArch σ J w y) : GL (Fin m) (AF F ⊗[F] E)) : Matrix (Fin m) (Fin m) (AF F ⊗[F] E)) - 1) := by sorry
