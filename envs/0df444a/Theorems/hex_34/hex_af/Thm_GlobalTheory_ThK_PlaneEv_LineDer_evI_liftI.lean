-- Prove2me | Theorems.hex_34.hex_af.Thm_GlobalTheory_ThK_PlaneEv_LineDer_evI_liftI
-- name    : GlobalTheory.ThK.PlaneEv.LineDer.evI_liftI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:29.338181+00:00
-- url     : https://prove2.me/theorems/34af4107-e7d7-505a-810a-2239880ec9fd
-- title:
--   Line Der: ev I lift I
-- statement:
--   The Line Der construction uses the ev I lift I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDerivativeExistence.lean#L18-L20

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDerivativeExistence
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv GlobalTheory.ThK.PlaneEv.LineDer
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.PlaneEv.LineDer.evI_liftI {κ : Type} (x : κ → mixedEmbedding.mixedSpace F) (i : κ) : evI F (liftI x i) = x i := by sorry
