-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.image_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:57:04.704638+00:00
-- url     : https://prove2.me/submissions/ba89412c-6a6d-48b8-ba82-1af2c369ebb3

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_5a.hex_28.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_mulVec_mem_lat
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution {m M : ℕ} (h : GL (Fin m) F)
    (h₁ : ∀ a b, (h : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F])
    (h₂ : ∀ a b, ((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a b ∈ 𝒪[F]) :
    (fun x => (h : Matrix (Fin m) (Fin m) F) *ᵥ x) '' lat F m M = lat F m M := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mulVec_mem_lat h₁ hx
  · refine ⟨((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *ᵥ x, mulVec_mem_lat h₂ hx, ?_⟩
    show (h : Matrix (Fin m) (Fin m) F) *ᵥ (((h⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
