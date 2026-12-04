-- Prove2me | Theorems.hex_06.hex_79.Thm_GlobalTheory_FramesExistLev_selfDual_frames_normal_at_level_places_of_charFrame
-- name    : GlobalTheory.FramesExistLev.selfDual_frames_normal_at_level_places_of_charFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:00.575479+00:00
-- url     : https://prove2.me/theorems/0679f4e8-8cbe-59a2-a813-6efa5ab2232c
-- title:
--   Frames Exist Lev: self Dual frames normal at level places of char Frame
-- statement:
--   The Frames Exist Lev construction uses the self Dual frames normal at level places of char Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualFramesNormalAtLevelPlacesOfCharFrame.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualFramesNormalAtLevelPlacesOfCharFrame.lean#L18-L65

import Mathlib
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAuxiliaryHyperbolicVectors
import Definitions.hex_28.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAdaptedVectorSystemECoZCo
import Definitions.hex_01.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexAtOfLevTransport
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualFramesNormalAtLevelPlacesOfCharFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi Formalism.IndefR.Seed.Frm IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FramesExistLev
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices

theorem GlobalTheory.FramesExistLev.selfDual_frames_normal_at_level_places_of_charFrame : ∀ (D : D7) (C : Formalism.L2.Host.CharFrame D) (Pg : Finset (Pl D.host.E)),
    (∀ PP, PP ∈ Pg ↔ ∃ l, C.P.Div l PP) → FramesExistDiagonal D Pg := by sorry
