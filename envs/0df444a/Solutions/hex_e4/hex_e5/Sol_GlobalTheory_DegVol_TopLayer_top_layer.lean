-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.top_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:37:34.973139+00:00
-- url     : https://prove2.me/submissions/178f5c5d-c484-4829-a2e2-191d7e0445e4

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Theorems.hex_0d.hex_ab.Thm_GlobalTheory_DegVol_TopLayer_isBlock_of_frame
import Theorems.hex_7e.hex_e9.Thm_GlobalTheory_DegVol_TopLayer_entries
import Theorems.hex_50.hex_d4.Thm_GlobalTheory_DegVol_TopLayer_attained
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_DegVol_RealMat_vInv_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
variable (N)
variable {N}
variable [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {L : Submodule (𝓞 K) V}
namespace GlobalTheory.DegVol.TopLayer
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (N : NF H r) (k : ℕ) (ι : Type) [Fintype ι] (σ : ι → (K →+* ℂ)) (β : Fin r → ℕ) (Φ : ι → V → Fin (2 * r + k + 1) → ℂ) (z z' : ι → Fin (2 * r + k + 1) → ℂ) (g : ι → Mat k r), IsPlaces σ → Module.finrank K V = 2 * r + k + 1 → (∀ v, IsFrameOf N k (σ v) (2 * Formalism.HermitianLatticesTheory.vInv K) β (Φ v) (z v) (z' v) (g v)) → ∀ L : Submodule (𝓞 K) V, IsUnimodMod H L (uPerp N.F N.F') (II N.F N.F') → N.F.z ∈ L → (∀ s ∈ N.Gam (N.Ref L), ∀ a b : Fin r, a < b → ∃ u : Fin r → K, s (N.F.e b.castSucc) = N.F.e b.castSucc + ∑ c, u c • N.F.e c.castSucc ∧ (∀ c, u c ∈ ipow N.𝔡 ((c.val : ℤ) - b.val)) ∧ ∀ c, (b ≤ c ∨ β c ≠ β b) → u c = 0) ∧ ∀ a b : Fin r, a < b → β a = β b → ∀ t ∈ ipow N.𝔡 ((a.val : ℤ) - b.val), ∃ s ∈ N.Gam (N.Ref L), ∀ c : Fin r, s (N.F.e c.castSucc) = N.F.e c.castSucc + (if c = b then t else 0) • N.F.e a.castSucc := by
  intro K V _ _ _ _ _ _ _ _ H _ r N k ι _ σ β Φ z z' g hpl _ hfr L _ _
  obtain ⟨v, -, -⟩ := hpl.2 (Classical.arbitrary (InfinitePlace K))
  have hρ : (2 * Formalism.HermitianLatticesTheory.vInv K : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (RealMat.vInv_pos K).ne'
  have hβ : IsBlock N β := isBlock_of_frame N hρ (hfr v)
  exact ⟨fun s hs _ b _ => entries hβ hs b, fun a b hab hb t ht => attained hβ hab hb ht⟩
end GlobalTheory.DegVol.TopLayer
