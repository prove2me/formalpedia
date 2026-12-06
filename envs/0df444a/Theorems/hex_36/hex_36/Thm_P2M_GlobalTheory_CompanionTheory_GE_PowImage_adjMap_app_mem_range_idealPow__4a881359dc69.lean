-- Prove2me | Theorems.hex_36.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_GE_PowImage_adjMap_app_mem_range_idealPow__4a881359dc69
-- name    : P2M_GlobalTheory_CompanionTheory_GE_PowImage_adjMap_app_mem_range_idealPow__4a881359dc69
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:59:56.076369+00:00
-- url     : https://prove2.me/theorems/3636188d-7380-500d-b591-396795ef179d
-- title:
--   P2 M Global Theory Companion Theory GE Pow Image adj Map app mem range ideal Pow  4a881359dc69: P2 M Global Theory Companion Theory GE Pow Image adj Map app mem range ideal Pow  4a881359dc69
-- statement:
--   The P2 M Global Theory Companion Theory GE Pow Image adj Map app mem range ideal Pow  4a881359dc69 construction uses the P2 M Global Theory Companion Theory GE Pow Image adj Map app mem range ideal Pow  4a881359dc69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSectionIdealPower.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSectionIdealPower.lean#L30-L67

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PowImage

theorem P2M_GlobalTheory_CompanionTheory_GE_PowImage_adjMap_app_mem_range_idealPow__4a881359dc69 {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X Z : Scheme.{0}} [Z.Over (Spec (.of A))] (φ : Z ⟶ X) {E : X.Modules} (S : ℕ → Subobject E)
    (B : Subobject ((Scheme.Modules.pullback φ).obj E)) (n : ℕ)
    (hB : B ⊔ powSub I _ (n + 1) = pullSys I φ E S n) (V : X.Opens) (x : Γ(E, V))
    (hx : x ∈ secs (S n) V) :
    (show Γ(cokernel B.arrow, φ ⁻¹ᵁ V) from (adjMap φ B).app V x) ∈
      Set.range ((idealPowι I (cokernel B.arrow) (n + 1)).app (φ ⁻¹ᵁ V)) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«PowImage».«adjMap_app_mem_range_idealPowι» := P2M_GlobalTheory_CompanionTheory_GE_PowImage_adjMap_app_mem_range_idealPow__4a881359dc69
