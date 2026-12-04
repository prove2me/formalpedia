-- Prove2me | Theorems.hex_1d.hex_02.Thm_GlobalTheory_Proof_localUnfoldingIntegrand_boundedSchwartz_intAt_chArg
-- name    : GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.intAt_chArg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:17:59.908643+00:00
-- url     : https://prove2.me/theorems/1d028fda-54e4-5157-b357-a07b58d71602
-- title:
--   local Unfolding Integrand bounded Schwartz: int At ch Arg
-- statement:
--   The local Unfolding Integrand bounded Schwartz construction uses the int At ch Arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalUnfoldingIntegrandBoundedSchwartz.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalUnfoldingIntegrandBoundedSchwartz.lean#L74-L79

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz
variable {E : Type} [Field E] {n' c' n c : ℕ}
variable [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
open NumberField IsDedekindDomain
variable {E : Type} [Field E] {n' c' n c : ℕ}
variable [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Proof.localUnfoldingIntegrand_boundedSchwartz.intAt_chArg
    {y : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)} (hy : _root_.GlobalTheory.QNormal.IntHom P y) :
    _root_.Formalism.L2.Col.IntAt P (_root_.Formalism.L2.Col.Loc.chArg y) := by sorry
