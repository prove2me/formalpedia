-- Prove2me | Theorems.hex_40.hex_34.Thm_GlobalTheory_ModuLR_det_lrLin
-- name    : GlobalTheory.ModuLR.det_lrLin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:38:04.811135+00:00
-- url     : https://prove2.me/theorems/403426b4-4b1f-59ab-a5c0-ede469809b8b
-- title:
--   Modu LR: det lr Lin
-- statement:
--   The Modu LR construction uses the det lr Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRestrictScalarsMatrixLeftRightMulAdeleTens.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRestrictScalarsMatrixLeftRightMulAdeleTens.lean#L59-L72

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
noncomputable section
open scoped Kronecker
open GlobalTheory GlobalTheory.ModuLR
variable {S : Type} [CommRing S] {m n : ℕ}

theorem GlobalTheory.ModuLR.det_lrLin (g : Matrix (Fin m) (Fin m) S) (a : Matrix (Fin n) (Fin n) S) :
    LinearMap.det (lrLin g a) = g.det ^ n * a.det ^ m := by sorry
