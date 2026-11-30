-- Prove2me | solution 1 for GlobalTheory.T.separately_finite_dim_functions_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:05.627021+00:00
-- url     : https://prove2.me/submissions/b7e63bb6-1f2b-48a0-aded-743b7a91f6c9

import Mathlib
import Definitions.hex_34.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparatelyFiniteDimFunctionsFinite
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_9a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparatelyFiniteDimFunctionsFiniteStatement
import Theorems.hex_61.hex_45.Thm_GlobalTheory_CompanionTheory_CTFin_ProdTrick_exists_finiteDimensional_of_slices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y : Type) (V₁ : Submodule ℂ (X → ℂ)) (V₂ : Submodule ℂ (Y → ℂ)), FiniteDimensional ℂ V₁ → FiniteDimensional ℂ V₂ → ∃ 𝓥 : Submodule ℂ (X × Y → ℂ), FiniteDimensional ℂ 𝓥 ∧ ∀ f : X × Y → ℂ, (∀ y, (fun x => f (x, y)) ∈ V₁) → (∀ x, (fun y => f (x, y)) ∈ V₂) → f ∈ 𝓥 := by
  first | exact @GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finiteDimensional_of_slices | exact GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finiteDimensional_of_slices | (intros; apply GlobalTheory.CompanionTheory.CTFin.ProdTrick.exists_finiteDimensional_of_slices <;> assumption)
end _root_.GlobalTheory.T
