-- Prove2me | Theorems.hex_2a.hex_d2.Thm_GlobalTheory_CoefDuty_Model_takenAfter_of_takenWild
-- name    : GlobalTheory.CoefDuty.Model.takenAfter_of_takenWild
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:16:45.359484+00:00
-- url     : https://prove2.me/theorems/2ad248aa-bae2-5ae6-9b5b-6a12b6958128
-- title:
--   Model: taken After of taken Wild
-- statement:
--   The Model construction uses the taken After of taken Wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LocalisationCoefficientExtensionIsWildInertiaCyc.lean#L101-L106

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}

theorem GlobalTheory.CoefDuty.Model.takenAfter_of_takenWild (N : NData R H what₂) (i : N.Loc) (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
    (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (h : TakenWild N i rep ρ) : GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.TakenAfter N i rep ρ := by sorry
