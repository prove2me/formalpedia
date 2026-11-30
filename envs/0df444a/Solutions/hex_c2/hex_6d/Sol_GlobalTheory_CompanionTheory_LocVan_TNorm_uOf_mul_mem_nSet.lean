-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.TNorm.uOf_mul_mem_nSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:46:38.049246+00:00
-- url     : https://prove2.me/submissions/947f0995-0ce1-4bb3-ad6f-e19b72c49f56

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
import Theorems.hex_c7.hex_90.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_ninv
import Theorems.hex_d4.hex_0a.Thm_GlobalTheory_CompanionTheory_LocVan_uOf_nmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.TNorm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan.TNorm
theorem _root_.solution {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂)
    (C : Set (GL (Fin n) ℂ)) (X : nilrad W₁ W₂) (x : GL (Fin n) ℂ) :
    uOf X * x ∈ nSet W₁ W₂ C ↔ x ∈ nSet W₁ W₂ C := by
  constructor
  · rintro ⟨Y, c, hc, h⟩
    refine ⟨nmul hW (ninv hW X) Y, c, hc, ?_⟩
    rw [uOf_nmul, uOf_ninv, mul_assoc, h, inv_mul_cancel_left]
  · rintro ⟨Y, c, hc, rfl⟩
    exact ⟨nmul hW X Y, c, hc, by rw [uOf_nmul, mul_assoc]⟩
end GlobalTheory.CompanionTheory.LocVan.TNorm
