-- Prove2me | Theorems.hex_20.hex_ef.Thm_GlobalTheory_LFun_HeckeScalar_heckeVec_dosetInd_eq_idem
-- name    : GlobalTheory.LFun.HeckeScalar.heckeVec_dosetInd_eq_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:33.584157+00:00
-- url     : https://prove2.me/theorems/20ef8567-567b-5951-8556-c7ef9f28b1c6
-- title:
--   Hecke Scalar: hecke Vec doset Ind eq idem
-- statement:
--   The Hecke Scalar construction uses the hecke Vec doset Ind eq idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CommutativeHeckeActsByScalarOnFixedVectors.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CommutativeHeckeActsByScalarOnFixedVectors.lean#L16-L39

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.HeckeScalar
open GlobalTheory.LFun.SatCompare GlobalTheory.LocGL
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {K : Subgroup G}

theorem GlobalTheory.LFun.HeckeScalar.heckeVec_dosetInd_eq_idem (hπ : GlobalTheory.LGrp.IsIrrSmooth π) (hc : IsCompact (K : Set G)) (hK : IsCommensurated K)
    (g : G) {z : V} (hz : z ∈ fixed π K) :
    ∃ N : ℂ, N ≠ 0 ∧ heckeVec π K (dosetInd ℂ K g) z = N • idem hπ.1 hc (π g z) := by sorry
