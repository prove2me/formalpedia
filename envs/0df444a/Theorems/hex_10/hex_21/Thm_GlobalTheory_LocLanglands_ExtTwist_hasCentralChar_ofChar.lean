-- Prove2me | Theorems.hex_10.hex_21.Thm_GlobalTheory_LocLanglands_ExtTwist_hasCentralChar_ofChar
-- name    : GlobalTheory.LocLanglands.ExtTwist.hasCentralChar_ofChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:45:24.176374+00:00
-- url     : https://prove2.me/theorems/10215328-277c-51fd-ae46-b1b2ae70902b
-- title:
--   Ext Twist: has Central Char of Char
-- statement:
--   The Ext Twist construction uses the has Central Char of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionCharacterTwist.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionCharacterTwist.lean#L28-L40

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_79.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLanglandsClassificationTwistMultisegmentStatement
import Definitions.hex_bc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSumTwistCompatStatement
import Definitions.hex_28.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsExtensionUniqueOnCuspidal
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsExtensionCharacterTwist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.ExtTwist
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.LocLanglands.ExtTwist.hasCentralChar_ofChar {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : HasCentralChar (IrrGL.ofChar χ hχ).rep χ := by sorry
