-- Prove2me | Theorems.hex_10.hex_47.Thm_GlobalTheory_SelObstruction_card_quot_le
-- name    : GlobalTheory.SelObstruction.card_quot_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:49:34.170459+00:00
-- url     : https://prove2.me/theorems/10470411-ac58-5ac0-ab8e-ac4fb2e3fd76
-- title:
--   Sel Obstruction: card quot le
-- statement:
--   The Sel Obstruction construction uses the card quot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerObstructionLeResidualSelmerSimpleExtension.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerObstructionLeResidualSelmerSimpleExtension.lean#L29-L35

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]

theorem GlobalTheory.SelObstruction.card_quot_le (N : Submodule R X) {Y : Type} [Finite Y] (f : X → Y) (hf : ∀ x x', f x = f x' → x - x' ∈ N) :
    Finite (X ⧸ N) ∧ Nat.card (X ⧸ N) ≤ Nat.card Y := by sorry
