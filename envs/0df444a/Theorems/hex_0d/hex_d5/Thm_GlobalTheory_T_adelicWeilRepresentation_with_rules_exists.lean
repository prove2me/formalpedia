-- Prove2me | Theorems.hex_0d.hex_d5.Thm_GlobalTheory_T_adelicWeilRepresentation_with_rules_exists
-- name    : GlobalTheory.T.adelicWeilRepresentation_with_rules_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:16:33.446827+00:00
-- url     : https://prove2.me/theorems/0dd5ed0d-854b-585d-bb33-b2f03ff197bb
-- title:
--   T: adelic Weil Representation with rules exists
-- statement:
--   The T construction uses the adelic Weil Representation with rules exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicWeilRepresentationWithRulesExistsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicWeilRepresentationWithRulesExistsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExists
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_22.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicWeilRepresentation_with_rules_exists : GlobalTheory.Published.WeilRepresentationUnitaryPair → ∀ D : D7, WeilEx D := by sorry
