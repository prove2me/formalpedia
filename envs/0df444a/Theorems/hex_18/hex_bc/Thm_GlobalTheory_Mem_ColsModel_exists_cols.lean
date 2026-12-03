-- Prove2me | Theorems.hex_18.hex_bc.Thm_GlobalTheory_Mem_ColsModel_exists_cols
-- name    : GlobalTheory.Mem.ColsModel.exists_cols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:35:21.709835+00:00
-- url     : https://prove2.me/theorems/18bc5e71-7f90-444f-86c4-e1f65ca94230
-- title:
--   Cols Model: exists cols
-- statement:
--   The Cols Model construction uses the exists cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPotential.lean#L200-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPotential.lean#L200-L211

import Mathlib
import Definitions.hex_c6.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralDetOfPreservesLattice
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColsModel
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.MemberTorsor
variable (B : Pre)
open Classical

theorem GlobalTheory.Mem.ColsModel.exists_cols (B : Base) : ∃ C : Cols B, (∀ u i, Nonempty ((C.mem u).C.cls i)) ∧
    (∀ u, (C.mem u).A.Mram ≠ ⊥) ∧ (∀ u i, (C.fm u).Fi i ≠ ⊥) ∧ C.mu0 ≠ C.muStar ∧ C.mu0 ≠ C.muStar' ∧
    C.muStar ≠ C.muStar' ∧ Function.Injective C.chiD ∧ ∀ u i c, C.chiD (C.detCls u i c) ≠ 1 := by sorry
