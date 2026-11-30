-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.TNorm.nSet_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:46:35.735131+00:00
-- url     : https://prove2.me/submissions/facd4318-66c5-45bf-8548-286abb4faf26

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer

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
theorem _root_.solution (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) {C C' : Set (GL (Fin n) ℂ)} (h : C ⊆ C') :
    nSet W₁ W₂ C ⊆ nSet W₁ W₂ C' := by
  rintro _ ⟨X, c, hc, rfl⟩
  exact ⟨X, c, h hc, rfl⟩
end GlobalTheory.CompanionTheory.LocVan.TNorm
