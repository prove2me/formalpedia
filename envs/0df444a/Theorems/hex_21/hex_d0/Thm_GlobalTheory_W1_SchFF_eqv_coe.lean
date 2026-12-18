-- Prove2me | Theorems.hex_21.hex_d0.Thm_GlobalTheory_W1_SchFF_eqv_coe
-- name    : GlobalTheory.W1.SchFF.eqv_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:08:42.34832+00:00
-- url     : https://prove2.me/theorems/21d09eae-0ed2-56a0-8c5c-a98709675af0
-- title:
--   Sch FF: eqv coe
-- statement:
--   The Sch FF construction uses the eqv coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteEtaleFunctionFieldIntegralClosureDifferent.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteEtaleFunctionFieldIntegralClosureDifferent.lean#L21-L23

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalOfFiniteSubringFractionStatement
import Definitions.hex_60.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralClosureOfFiniteMapIntegrallyClosedSubrinStatement
import Definitions.hex_1a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormallyUnramifiedDifferentialsSpan
import Definitions.hex_5f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegrallyClosedSectionsOfSmoothComplexStatement
import Definitions.hex_7d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteEtaleFunctionFieldIntegralClosureDifferent
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
noncomputable section
open GlobalTheory GlobalTheory.W1 GlobalTheory.W1.SchFF

theorem GlobalTheory.W1.SchFF.eqv_coe {A K σ : Type} [CommRing A] [CommRing K] [SetLike σ K] [SubringClass σ K] (g : A →+* K)
    (hg : Function.Injective g) (S : σ) (hS : ∀ y, y ∈ S ↔ ∃ f, g f = y) (a : A) :
    ((eqv g hg S hS a : S) : K) = g a := by sorry

attribute [defeq] GlobalTheory.W1.SchFF.eqv_coe
