-- Prove2me | Theorems.hex_00.hex_a8.Thm_GlobalTheory_BCT_UnitStable_clSum_eq_one
-- name    : GlobalTheory.BCT.UnitStable.clSum_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:21:50.250509+00:00
-- url     : https://prove2.me/theorems/00a80ec0-e65e-57b8-80c7-b70b3b4e19f6
-- title:
--   Unit Stable: cl Sum eq one
-- statement:
--   The Unit Stable construction uses the cl Sum eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAll.lean#L203-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAll.lean#L203-L224

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_bb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnitStatement
import Definitions.hex_c8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomialsStatement
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedQuadraticDatumAtInertPlace
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorOfSeparableCharpolyField
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorSemilocalOfCyclicVectorField
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open Matrix
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.UnitStable
variable {G : Type} [Group G]

theorem GlobalTheory.BCT.UnitStable.clSum_eq_one [TopologicalSpace G] (θ : G →* G) (K : Subgroup G) (S : Set G) (f : G → ℂ)
    (hS : ∀ g, ∀ y ∈ S, g⁻¹ * y * θ g ∈ S)
    (hf : ∀ y ∈ S, twOrb θ K y f = if ∃ g, g⁻¹ * y * θ g ∈ K then 1 else 0)
    (hex : ∃ y ∈ S, y ∈ K) (hun : ∀ y ∈ S, ∀ z ∈ S, y ∈ K → z ∈ K → ∃ g, z = g⁻¹ * y * θ g) :
    clSum θ K S 1 f = 1 := by sorry
