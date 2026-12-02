-- Prove2me | Theorems.hex_06.hex_c9.Thm_GlobalTheory_TypeInertia_mem_rootsBar
-- name    : GlobalTheory.TypeInertia.mem_rootsBar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:52.352733+00:00
-- url     : https://prove2.me/theorems/06c9ea83-74b9-4e7d-9635-338acd4f3410
-- title:
--   Type Inertia: mem roots Bar
-- statement:
--   The Type Inertia construction uses the mem roots Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyZeroOfDeRhamCharacter.lean#L131-L135

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
variable {g : ℕ} [hg : Fact g.Prime]

theorem GlobalTheory.TypeInertia.mem_rootsBar {S : (ZMod g)[X]} (hS : S ≠ 0) {y : Formalism.CyclotomicNorms.Fbar g} :
    y ∈ Formalism.CyclotomicNorms.rootsBar S ↔ aeval y S = 0 := by sorry
