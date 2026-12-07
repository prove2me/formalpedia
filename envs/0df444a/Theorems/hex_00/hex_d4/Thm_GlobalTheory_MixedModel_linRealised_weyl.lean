-- Prove2me | Theorems.hex_00.hex_d4.Thm_GlobalTheory_MixedModel_linRealised_weyl
-- name    : GlobalTheory.MixedModel.linRealised_weyl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:53:40.407742+00:00
-- url     : https://prove2.me/theorems/00d4aa4b-f793-55da-82d8-43de4a98e1e9
-- title:
--   Mixed Model: lin Realised weyl
-- statement:
--   The Mixed Model construction uses the lin Realised weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinRealisedUnip.lean#L88-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinRealisedUnip.lean#L88-L107

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinRealisedUnip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicSvN
open scoped Matrix
open GlobalTheory GlobalTheory.MixedModel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.AdelicSvN.Weyl MeasureTheory GroundTheory.Global GroundTheory.Automorphic.GJMatrix

theorem GlobalTheory.MixedModel.linRealised_weyl (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    LinRealised ψ (Matrix.fromBlocks (0 : Matrix κ κ F) 1 (-1) 0) := by sorry
