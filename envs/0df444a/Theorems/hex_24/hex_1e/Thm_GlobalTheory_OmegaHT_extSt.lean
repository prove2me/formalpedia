-- Prove2me | Theorems.hex_24.hex_1e.Thm_GlobalTheory_OmegaHT_extSt
-- name    : GlobalTheory.OmegaHT.extSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:22:36.218985+00:00
-- url     : https://prove2.me/theorems/241e1fa2-d625-59ee-88a2-49314f850150
-- title:
--   Omega HT: ext St
-- statement:
--   The Omega HT construction uses the ext St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaExtensionStatement.lean#L28-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaExtensionStatement.lean#L28-L51

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_b2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleMapDeterminedGeneric
import Definitions.hex_39.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatement
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.Twist (resM)
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.OmegaHT

theorem GlobalTheory.OmegaHT.extSt : ExtSt := by sorry
