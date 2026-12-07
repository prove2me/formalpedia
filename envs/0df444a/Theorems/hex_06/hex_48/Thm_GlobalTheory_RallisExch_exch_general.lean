-- Prove2me | Theorems.hex_06.hex_48.Thm_GlobalTheory_RallisExch_exch_general
-- name    : GlobalTheory.RallisExch.exch_general
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:16.504785+00:00
-- url     : https://prove2.me/theorems/0648674e-5032-56d5-951e-afbee56785d5
-- title:
--   Rallis Exch: exch general
-- statement:
--   The Rallis Exch construction uses the exch general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilSumDoubleIntegralExchangeCuspForms.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilSumDoubleIntegralExchangeCuspForms.lean#L17-L57

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_9b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermStronglyMeasurableStatement
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CountableDoubledHermitianLagrangiansStatement
import Definitions.hex_d6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilSumDoubleIntegralExchangeCuspForms
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RallisExch

theorem GlobalTheory.RallisExch.exch_general {X ι : Type*} [MeasurableSpace X] [Countable ι] (ν : Measure X) [SFinite ν] (𝓖 : Set X)
    (T : ι → X × X → ℂ) (a b : X → ℂ)
    (hT : ∀ Y, AEStronglyMeasurable (T Y) ((ν.prod ν).restrict (𝓖 ×ˢ 𝓖)))
    (ha : AEStronglyMeasurable a (ν.restrict 𝓖)) (hb : AEStronglyMeasurable b (ν.restrict 𝓖))
    (hfin : ∫⁻ g₁ in 𝓖, ∫⁻ g₂ in 𝓖, ∑' Y, ‖T Y (g₁, g₂)‖ₑ * ‖a g₁‖ₑ * ‖b g₂‖ₑ ∂ν ∂ν ≠ ⊤) :
    (∀ Y, IntegrableOn (fun p : X × X => star (a p.1) * b p.2 * T Y p) (𝓖 ×ˢ 𝓖) (ν.prod ν)) ∧
    Summable (fun Y => ∫ p in 𝓖 ×ˢ 𝓖, star (a p.1) * b p.2 * T Y p ∂(ν.prod ν)) ∧
    ∫ p in 𝓖 ×ˢ 𝓖, star (a p.1) * b p.2 * ∑' Y, T Y p ∂(ν.prod ν) =
      ∑' Y, ∫ p in 𝓖 ×ˢ 𝓖, star (a p.1) * b p.2 * T Y p ∂(ν.prod ν) := by sorry
