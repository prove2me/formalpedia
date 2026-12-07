-- Prove2me | Theorems.hex_0e.hex_e3.Thm_GlobalTheory_ThK_SoPolSplit_pure_smul
-- name    : GlobalTheory.ThK.SoPolSplit.pure_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:00.140607+00:00
-- url     : https://prove2.me/theorems/0ee33c42-18d2-5620-9f0c-873466876809
-- title:
--   So Pol Split: pure smul
-- statement:
--   The So Pol Split construction uses the pure smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L88-L91

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.SoPolSplit.pure_smul {κ : Type} [Fintype κ] (c : ℂ) (f : SInf F κ) (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ) :
    pure (c • f) φ = c • pure f φ := by sorry
