-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.adelicChar_neg_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:01.827542+00:00
-- url     : https://prove2.me/submissions/88b24555-5bc0-41a9-9c86-d0d232411d38

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_c9.hex_d7.Thm_GlobalTheory_CompanionTheory_RsWhittaker_infiniteTrace_eq
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.CompanionTheory.RsWhittaker
theorem _root_.solution {x : 𝔸[ℚ]} (hx : x.2 ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    ((adelicChar ℚ (-x) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (RationalIdeles.realEquiv x.1 : ℝ)) := by
  have hm : -x ∈ invDifferentAdeles ℚ := mem_invDifferentAdeles.2
    (neg_mem (mem_finiteInvDifferent_of_mem_integralFiniteAdeles hx))
  rw [adelicChar_of_mem_invDifferentAdeles hm, Real.fourierChar_apply]
  have : -(infiniteTrace ℚ (-x).1) = RationalIdeles.realEquiv x.1 := by
    rw [infiniteTrace_eq]
    change -(RationalIdeles.realEquiv (-x.1)) = _
    rw [map_neg, neg_neg]
  rw [this]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.RsWhittaker
