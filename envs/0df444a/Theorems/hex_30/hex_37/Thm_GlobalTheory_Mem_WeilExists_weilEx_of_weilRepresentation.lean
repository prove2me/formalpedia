-- Prove2me | Theorems.hex_30.hex_37.Thm_GlobalTheory_Mem_WeilExists_weilEx_of_weilRepresentation
-- name    : GlobalTheory.Mem.WeilExists.weilEx_of_weilRepresentation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:04:43.658623+00:00
-- url     : https://prove2.me/theorems/3037e4cb-1e91-51c6-b1f3-faa3749bcaea
-- title:
--   Weil Exists: weil Ex of weil Representation
-- statement:
--   The Weil Exists construction uses the weil Ex of weil Representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicWeilRepresentationWithRulesExists.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicWeilRepresentationWithRulesExists.lean#L13-L16

import Mathlib
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationRulesHoldStatement
import Definitions.hex_1e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilExists

theorem GlobalTheory.Mem.WeilExists.weilEx_of_weilRepresentation : GlobalTheory.Published.WeilRepresentationUnitaryPair → ∀ D : D7, WeilEx D := by sorry
