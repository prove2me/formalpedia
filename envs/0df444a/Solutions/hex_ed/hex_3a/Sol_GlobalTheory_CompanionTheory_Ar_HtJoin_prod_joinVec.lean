-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.prod_joinVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:16.793809+00:00
-- url     : https://prove2.me/submissions/afbfda92-31f3-4b19-9e59-b2f74d9c82a7

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {K₁ K₂ : Type} {J₁ : K₁ → Type} {J₂ : K₂ → Type} {m : ℕ} {Ω : Type}
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution [Fintype K₁] [Fintype K₂] [CommMonoid Ω] (a : (Σ k, J₁ k) → Ω) (b : (Σ k, J₂ k) → Ω)
    (w : Fin m → Ω) (c : (k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) :
    ∏ k, joinVec a b w ⟨k, c k⟩ =
      (∏ k, a ⟨k, c (.inl k)⟩) * (∏ k, b ⟨k, c (.inr (.inl k))⟩) * w (c (.inr (.inr ()))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [joinVec, mul_assoc]
end GlobalTheory.CompanionTheory.Ar.HtJoin
