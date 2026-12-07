-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.ord_int_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:59.95065+00:00
-- url     : https://prove2.me/submissions/7603274e-2fdf-4e29-a30b-82f5ee03b390

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_ca.hex_66.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_mem_O_iff
import Theorems.hex_44.hex_26.Thm_GroundTheory_LocalField_ord_unit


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
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (v : Pl) (e : (v.adicCompletionIntegers ℚ)ˣ) :
    ord (((e : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) : Qv v) = 0 := by
  have h1 : (((e : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) : Qv v) ∈ 𝒪[Qv v] :=
    (mem_O_iff v _).2 (e : v.adicCompletionIntegers ℚ).2
  have h2 : ((((e⁻¹ : (v.adicCompletionIntegers ℚ)ˣ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) : Qv v) ∈ 𝒪[Qv v] :=
    (mem_O_iff v _).2 ((e⁻¹ : (v.adicCompletionIntegers ℚ)ˣ) : v.adicCompletionIntegers ℚ).2
  have h3 := congrArg (Subtype.val) e.mul_inv
  have h4 := congrArg (Subtype.val) e.inv_mul
  exact ord_unit (K := Qv v) (⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext h3, Subtype.ext h4⟩ : 𝒪[Qv v]ˣ)
end GlobalTheory.CompanionTheory.NewformLiftDecay
