-- Prove2me | Theorems.hex_0d.hex_85.Thm_GlobalTheory_residue_algebraMap_eq_zero_iff_mem
-- name    : GlobalTheory.residue_algebraMap_eq_zero_iff_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:37:23.580385+00:00
-- url     : https://prove2.me/theorems/0d85a321-00ba-4897-93cd-89589073a6d7
-- title:
--   Global Theory: residue algebra Map eq zero iff mem
-- statement:
--   The Global Theory construction uses the residue algebra Map eq zero iff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericResidueLinearIndependence.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericResidueLinearIndependence.lean#L19-L24

import Mathlib
import Definitions.hex_9d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationSplitKaehlerDSmoothStatement
import Definitions.hex_e4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BertiniGeneralMembersNoDerivativeRelationStatement
import Definitions.hex_8e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericResidueLinearIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.residue_algebraMap_eq_zero_iff_mem {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R]
    [Algebra A R] (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime R q] (x : A) :
    residue R (algebraMap A R x) = 0 ↔ x ∈ q := by sorry
