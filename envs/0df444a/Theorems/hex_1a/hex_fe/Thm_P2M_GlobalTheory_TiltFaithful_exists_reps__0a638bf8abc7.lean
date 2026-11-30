-- Prove2me | Theorems.hex_1a.hex_fe.Thm_P2M_GlobalTheory_TiltFaithful_exists_reps__0a638bf8abc7
-- name    : P2M_GlobalTheory_TiltFaithful_exists_reps__0a638bf8abc7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:22:20.242573+00:00
-- url     : https://prove2.me/theorems/1afe6a74-bb7e-5e49-9336-0b44fa5e916c
-- title:
--   P2 M Global Theory Tilt Faithful exists reps  0a638bf8abc7: P2 M Global Theory Tilt Faithful exists reps  0a638bf8abc7
-- statement:
--   The P2 M Global Theory Tilt Faithful exists reps  0a638bf8abc7 construction uses the P2 M Global Theory Tilt Faithful exists reps  0a638bf8abc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L15-L36

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful

theorem P2M_GlobalTheory_TiltFaithful_exists_reps__0a638bf8abc7 {G : Type*} [Group G] (H U W : Subgroup G) [W.FiniteIndex] (hW : H ⊓ W ≤ U) :
    ∃ S : Finset G, Reps H U S := by sorry

alias «GlobalTheory».«TiltFaithful».«exists_reps'» := P2M_GlobalTheory_TiltFaithful_exists_reps__0a638bf8abc7
