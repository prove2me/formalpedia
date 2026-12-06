-- Prove2me | Theorems.hex_3c.hex_d8.Thm_GlobalTheory_ThK_PlaneEv_Clo_coe_Dop
-- name    : GlobalTheory.ThK.PlaneEv.Clo.coe_Dop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:28.794735+00:00
-- url     : https://prove2.me/theorems/3cd8188f-687c-5302-a38c-16585c748b66
-- title:
--   Clo: coe Dop
-- statement:
--   The Clo construction uses the coe Dop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneEvaluationClosureDerivatives.lean#L88-L90

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneEvaluationClosureDerivatives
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.Clo
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.PlaneEv.Clo.coe_Dop (hD : HasDH F κ) (a b : κ → mixedEmbedding.mixedSpace F) (f : SInf F κ) :
    ⇑(Dop hD a b f) = dH a b ⇑f := by sorry
