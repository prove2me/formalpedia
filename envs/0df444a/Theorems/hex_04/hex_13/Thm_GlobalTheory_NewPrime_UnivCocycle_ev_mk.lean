-- Prove2me | Theorems.hex_04.hex_13.Thm_GlobalTheory_NewPrime_UnivCocycle_ev_mk
-- name    : GlobalTheory.NewPrime.UnivCocycle.ev_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:57:58.204679+00:00
-- url     : https://prove2.me/theorems/0413ec5d-ad59-525f-9c15-0694a39c1418
-- title:
--   Univ Cocycle: ev mk
-- statement:
--   The Univ Cocycle construction uses the ev mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniversalSelmerCocycleBaseChange.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniversalSelmerCocycleBaseChange.lean#L26-L28

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_59.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerCocyclesScalarChangeTransferStatement
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_2b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniversalSelmerCocycleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.UnivCocycle

theorem GlobalTheory.NewPrime.UnivCocycle.ev_mk {B Y : Type} [CommRing B] [AddCommGroup Y] [Module B Y] {a : ℕ} (Ψ : Matrix (Fin a) (Fin a) B) (x : Fin a → Y)
    (hx : matAct Ψ x = 0) (v : Fin a → B) : ev Ψ x hx (Submodule.Quotient.mk v) = ∑ j, v j • x j := by sorry
