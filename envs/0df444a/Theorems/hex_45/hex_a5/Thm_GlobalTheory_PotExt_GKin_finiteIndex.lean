-- Prove2me | Theorems.hex_45.hex_a5.Thm_GlobalTheory_PotExt_GKin_finiteIndex
-- name    : GlobalTheory.PotExt.GKin_finiteIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:17:07.116897+00:00
-- url     : https://prove2.me/theorems/45a5bc79-651b-5584-9ee0-5488377dfbce
-- title:
--   Pot Ext: GKin finite Index
-- statement:
--   The Pot Ext construction uses the GKin finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxUnramifiedSubfieldStableOfNormal.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxUnramifiedSubfieldStableOfNormal.lean#L130-L134

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedSubfieldStableOfNormal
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
open GlobalTheory GlobalTheory.PotExt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PotExt.GKin_finiteIndex {K K' : FinExt l} (h : K.1 ≤ K'.1) : (GKin h).FiniteIndex := by sorry
