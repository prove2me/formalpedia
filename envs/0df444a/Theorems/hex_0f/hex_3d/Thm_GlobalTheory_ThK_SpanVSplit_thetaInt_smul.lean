-- Prove2me | Theorems.hex_0f.hex_3d.Thm_GlobalTheory_ThK_SpanVSplit_thetaInt_smul
-- name    : GlobalTheory.ThK.SpanVSplit.thetaInt_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:09:50.354854+00:00
-- url     : https://prove2.me/theorems/0f3d5a38-2263-57db-989f-199ccf3a67db
-- title:
--   Span VSplit: theta Int smul
-- statement:
--   The Span VSplit construction uses the theta Int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAdaptedInvariance.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftAdaptedInvariance.lean#L26-L31

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransfer
import Definitions.hex_6c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftAdaptedInvariance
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SpanVSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.SpanVSplit.thetaInt_smul {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (om : Rep σ X W) (z : ℂ)
    (Φ : (Fin n × Fin d → AF F) → ℂ) : M.I om (z • Φ) = z • M.I om Φ := by sorry
