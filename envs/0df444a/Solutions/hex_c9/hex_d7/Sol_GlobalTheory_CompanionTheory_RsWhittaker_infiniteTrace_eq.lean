-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.infiniteTrace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:45.924202+00:00
-- url     : https://prove2.me/submissions/6db3cf80-a569-4b2e-a585-d8121def849c

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_bb.hex_61.Thm_GroundTheory_Global_RationalIdeles_realEquiv_apply
import Theorems.hex_4d.hex_f0.Thm_GroundTheory_Global_infiniteTrace_apply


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
theorem _root_.solution (x : InfiniteAdeleRing ℚ) : infiniteTrace ℚ x = RationalIdeles.realEquiv x := by
  rw [infiniteTrace_apply, Fintype.sum_unique, InfinitePlace.mult_isReal ⟨_, RationalIdeles.isReal_infinitePlace default⟩,
    Nat.cast_one, one_mul, RationalIdeles.realEquiv_apply,
    ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (RationalIdeles.isReal_infinitePlace default), Complex.ofReal_re]
end GlobalTheory.CompanionTheory.RsWhittaker
