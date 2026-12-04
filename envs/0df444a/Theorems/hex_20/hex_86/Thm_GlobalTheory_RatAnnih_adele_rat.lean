-- Prove2me | Theorems.hex_20.hex_86.Thm_GlobalTheory_RatAnnih_adele_rat
-- name    : GlobalTheory.RatAnnih.adele_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:05:12.170562+00:00
-- url     : https://prove2.me/theorems/20868363-4a41-54e1-a1a7-84a7b7b21f63
-- title:
--   Rat Annih: adele rat
-- statement:
--   The Rat Annih construction uses the adele rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalSymplecticPointsSelfAnnihilator.lean#L83-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalSymplecticPointsSelfAnnihilator.lean#L83-L126

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RatAnnih
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatAnnih.adele_rat {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) (hv : ∀ v, ∃ y, psiV F ψ v y ≠ 1)
    (L : Ainf F →+ ℂ) (hL : Continuous L)
    (hT : ∀ x : F, L (algebraMap F _ x) = ((Algebra.trace ℚ F x : ℚ) : ℂ))
    (hinf : ∀ x, psiInf F ψ x = Complex.exp (-(2 * Real.pi * Complex.I * L x))) (a : AF F)
    (h : ∀ c : F, ψ (a * algebraMap F _ c) = 1) : ∃ d : F, a = algebraMap F _ d := by sorry
