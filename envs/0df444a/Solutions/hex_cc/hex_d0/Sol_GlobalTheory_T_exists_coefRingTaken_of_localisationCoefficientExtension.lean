-- Prove2me | solution 1 for GlobalTheory.T.exists_coefRingTaken_of_localisationCoefficientExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:33:19.592085+00:00
-- url     : https://prove2.me/submissions/ce460674-00bd-4f7c-9a9d-ba289da49e13

import Mathlib
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExteStatement
import Theorems.hex_89.hex_e0.Thm_GlobalTheory_CoefDuty_Take_takenWild_of_locExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N₀ N₁ : NData R H what₂) (A₀ : NAut N₀) (A₁ : NAut N₁) (i₀ : N₀.Loc) (i₁ : N₁.Loc), LocExt N₀ N₁ A₀ A₁ i₀ i₁ → ∀ S : Set ℂ, Chosen N₀ A₀ i₀ S → Contains N₁ A₁ i₁ S → ∃ r ρ, GoodR N₁ i₁ r ∧ TakenWild N₁ i₁ r ρ := by
  first | exact @GlobalTheory.CoefDuty.Take.takenWild_of_locExt | exact GlobalTheory.CoefDuty.Take.takenWild_of_locExt | (intros; apply GlobalTheory.CoefDuty.Take.takenWild_of_locExt <;> assumption)
end _root_.GlobalTheory.T
