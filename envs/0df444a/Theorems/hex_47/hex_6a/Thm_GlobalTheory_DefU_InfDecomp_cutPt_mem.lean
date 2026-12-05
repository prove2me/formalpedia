-- Prove2me | Theorems.hex_47.hex_6a.Thm_GlobalTheory_DefU_InfDecomp_cutPt_mem
-- name    : GlobalTheory.DefU.InfDecomp.cutPt_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:05:50.110154+00:00
-- url     : https://prove2.me/theorems/476adbe5-3eaa-5f58-a6c1-d8cfeada5b58
-- title:
--   Inf Decomp: cut Pt mem
-- statement:
--   The Inf Decomp construction uses the cut Pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteUnitaryInfinitePointEqListProdPlaceParts.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteUnitaryInfinitePointEqListProdPlaceParts.lean#L26-L26

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryInfinitePointEqListProdPlaceParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.InfDecomp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.DefU.InfDecomp.cutPt_mem (v : InfinitePlace E) (x : UA E n) : cutPt v x ∈ embU n v.embedding := by sorry
