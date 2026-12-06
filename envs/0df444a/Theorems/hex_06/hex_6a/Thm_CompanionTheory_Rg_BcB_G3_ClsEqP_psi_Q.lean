-- Prove2me | Theorems.hex_06.hex_6a.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_psi_Q
-- name    : CompanionTheory.Rg.BcB.G3.ClsEqP.psi_Q
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:46:27.66521+00:00
-- url     : https://prove2.me/theorems/066acdf7-d203-5995-980c-c6864a0a7a10
-- title:
--   Cls Eq P: psi Q
-- statement:
--   The Cls Eq P construction uses the psi Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsEq.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/PClsEq.lean#L27-L29

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_00.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]

theorem CompanionTheory.Rg.BcB.G3.ClsEqP.psi_Q (ρ : B →+* Matrix (Fin n) (Fin n) k) (s : k) (u v : B) :
    psi ρ s (C u - X * C v) = ρ u - s • ρ v := by sorry
