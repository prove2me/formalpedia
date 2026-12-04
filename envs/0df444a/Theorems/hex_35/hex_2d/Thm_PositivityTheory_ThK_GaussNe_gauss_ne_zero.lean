-- Prove2me | Theorems.hex_35.hex_2d.Thm_PositivityTheory_ThK_GaussNe_gauss_ne_zero
-- name    : PositivityTheory.ThK.GaussNe.gauss_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:07:04.394008+00:00
-- url     : https://prove2.me/theorems/352d7c50-1538-5b92-996a-5c9e1006b856
-- title:
--   Gauss Ne: gauss ne zero
-- statement:
--   The Gauss Ne construction uses the gauss ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/FacNeGauss.lean#L426-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/WeilDomination/FacNeGauss.lean#L426-L493

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.GaussNe
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] PositivityTheory.ThK.GaussNe.locFieldPl

theorem PositivityTheory.ThK.GaussNe.gauss_ne_zero : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (v : Pl F)
    (ν : (Fv F v)ˣ →* ℂˣ), PsiUnr ψ v → Continuous (fun x : (Fv F v)ˣ => (ν x : ℂ)) →
    (∃ x : (Fv F v)ˣ, (x : Fv F v) ∈ v.adicCompletionIntegers F ∧
      ((x⁻¹ : (Fv F v)ˣ) : Fv F v) ∈ v.adicCompletionIntegers F ∧ ν x ≠ 1) → gauss ψ ν ≠ 0 := by sorry
