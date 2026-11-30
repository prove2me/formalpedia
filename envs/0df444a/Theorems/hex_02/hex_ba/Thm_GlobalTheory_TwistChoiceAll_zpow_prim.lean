-- Prove2me | Theorems.hex_02.hex_ba.Thm_GlobalTheory_TwistChoiceAll_zpow_prim
-- name    : GlobalTheory.TwistChoiceAll.zpow_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:11:43.843327+00:00
-- url     : https://prove2.me/theorems/02baf2f6-286e-5831-bbcb-376c31c2facd
-- title:
--   Twist Choice All: zpow prim
-- statement:
--   The Twist Choice All construction uses the zpow prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleIndexBoundAllPowersOfConditions.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleIndexBoundAllPowersOfConditions.lean#L31-L36

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryPlaceFamilyAtLevelMono
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleIndexBoundAllPowersOfConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.TwistChoice
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoiceAll
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.TwistChoiceAll.zpow_prim (i : X.Tw) (k : ℕ) {a : ℤ} (ha : IsCoprime a (X.l i : ℤ)) :
    IsPrimitiveRoot ((X.zk i k ^ a : (X.Ok i k)ˣ) : X.Ok i k) (X.l i ^ k) := by sorry
