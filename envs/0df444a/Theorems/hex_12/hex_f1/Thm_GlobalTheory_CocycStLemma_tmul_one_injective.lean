-- Prove2me | Theorems.hex_12.hex_f1.Thm_GlobalTheory_CocycStLemma_tmul_one_injective
-- name    : GlobalTheory.CocycStLemma.tmul_one_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:15:26.5534+00:00
-- url     : https://prove2.me/theorems/12f14c5d-b610-5776-b19b-c4c3e98ab1f7
-- title:
--   Cocyc St Lemma: tmul one injective
-- statement:
--   The Cocyc St Lemma construction uses the tmul one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleOfSemistableCoboundary.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCocycleOfSemistableCoboundary.lean#L11-L21

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCochainOfDeRhamCoboundaryStatement
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDeRhamOfCoboundarySemistableStatement
import Definitions.hex_62.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleOfSemistableCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CocycStLemma

theorem GlobalTheory.CocycStLemma.tmul_one_injective {F V B : Type} [Field F] [AddCommGroup V] [Module F V] [Ring B] [Algebra F B]
    [Nontrivial B] : Function.Injective (fun v : V => v ⊗ₜ[F] (1 : B)) := by sorry
