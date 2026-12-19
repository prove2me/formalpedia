-- Prove2me | Theorems.hex_35.hex_84.Thm_GlobalTheory_Ord2_GwIneq_CardOrd_exists_ne_one
-- name    : GlobalTheory.Ord2.GwIneq.CardOrd.exists_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:15:32.30675+00:00
-- url     : https://prove2.me/theorems/35849066-b364-5a1c-9a2c-9c4f5182e3eb
-- title:
--   Card Ord: exists ne one
-- statement:
--   The Card Ord construction uses the exists ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardOrdinaryLocalConditionModPrimePowLeConstMul.lean#L165-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardOrdinaryLocalConditionModPrimePowLeConstMul.lean#L165-L197

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_6b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCharacterH1FiniteLevels
import Definitions.hex_35.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitCharacterOfIntegralCyclotomicProduct
import Definitions.hex_d4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLePowIffDvd
import Definitions.hex_2f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergOrdinaryOfVanishingOnCycloKernel
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_02.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardOrdinaryLocalConditionModPrimePowLeConstMul
import Theorems.hex_a1.hex_d7.Thm_Formalism_FrobeniusOrbits_SplitK_exists_ne_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0e.hex_cd.Thm_GlobalTheory_SplitWeil_HasConductor_exists_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq GlobalTheory.Ord2.GwIneq.CardOrd
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable [IsAlgClosure ℚ Ω]

theorem GlobalTheory.Ord2.GwIneq.CardOrd.exists_ne_one (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l) (hW : Nf e S A W) :
    ∃ s ∈ Dec (F := ℚ) A, mat W s 0 0 ≠ 1 := by sorry
