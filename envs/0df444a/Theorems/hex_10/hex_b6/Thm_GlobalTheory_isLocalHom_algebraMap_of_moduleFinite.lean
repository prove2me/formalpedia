-- Prove2me | Theorems.hex_10.hex_b6.Thm_GlobalTheory_isLocalHom_algebraMap_of_moduleFinite
-- name    : GlobalTheory.isLocalHom_algebraMap_of_moduleFinite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:36:49.329701+00:00
-- url     : https://prove2.me/theorems/10b60945-51c8-533e-b326-31e07031d5ad
-- title:
--   Global Theory: is Local Hom algebra Map of module Finite
-- statement:
--   The Global Theory construction uses the is Local Hom algebra Map of module Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSepClosedResidueFieldOfModuleFinite.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSepClosedResidueFieldOfModuleFinite.lean#L10-L22

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSepClosedResidueFieldOfModuleFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.isLocalHom_algebraMap_of_moduleFinite (R T : Type) [CommRing R] [IsLocalRing R]
    [CommRing T] [IsLocalRing T] [Algebra R T] [Module.Finite R T] :
    IsLocalHom (algebraMap R T) := by sorry
