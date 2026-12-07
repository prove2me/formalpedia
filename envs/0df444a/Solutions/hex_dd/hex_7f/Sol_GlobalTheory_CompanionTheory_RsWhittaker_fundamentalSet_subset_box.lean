-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.fundamentalSet_subset_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:53.687488+00:00
-- url     : https://prove2.me/submissions/60a71935-82ff-4a44-8cce-50c0a7c5c8f2

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion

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
theorem _root_.solution : fundamentalSet ℚ ⊆ (closure (fundamentalSetInfinite ℚ) ×ˢ
    (integralFiniteAdeles (𝓞 ℚ) ℚ : Set 𝔸f) : Set 𝔸[ℚ]) :=
  Set.prod_mono subset_closure subset_rfl
end GlobalTheory.CompanionTheory.RsWhittaker
