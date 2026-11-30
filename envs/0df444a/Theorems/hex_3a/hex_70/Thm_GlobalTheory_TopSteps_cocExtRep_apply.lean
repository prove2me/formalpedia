-- Prove2me | Theorems.hex_3a.hex_70.Thm_GlobalTheory_TopSteps_cocExtRep_apply
-- name    : GlobalTheory.TopSteps.cocExtRep_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:45.378589+00:00
-- url     : https://prove2.me/theorems/3a7007f5-3b11-5d44-b04a-f414ce6a7775
-- title:
--   Top Steps: coc Ext Rep apply
-- statement:
--   The Top Steps construction uses the coc Ext Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulAdd.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmulAdd.lean#L22-L25

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_21.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddle
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.TopSteps

theorem GlobalTheory.TopSteps.cocExtRep_apply {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : Representation k G V) (Z : G → W →ₗ[k] V) (h1 : ∀ w, Z 1 w = 0)
    (hm : ∀ σ τ w, Z (σ * τ) w = ρ σ (Z τ w) + Z σ w) (σ : G) (x : V × W) :
    cocExtRep ρ Z h1 hm σ x = (ρ σ x.1 + Z σ x.2, x.2) := by sorry
