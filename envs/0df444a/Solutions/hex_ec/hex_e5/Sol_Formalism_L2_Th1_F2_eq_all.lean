-- Prove2me | solution 1 for Formalism.L2.Th1.F2.eq_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:04:30.254017+00:00
-- url     : https://prove2.me/submissions/b95feee5-db83-47be-bb67-3093148b1664

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (L : PeriodPair) (ω₀ : ℂ) (G : ℂ → ℂ)
    (h1 : ∀ z, G (z + L.ω₁) = F.thetaZeroCharacter L ω₀ L.ω₁ * ee L z L.ω₁ * G z)
    (h2 : ∀ z, G (z + L.ω₂) = F.thetaZeroCharacter L ω₀ L.ω₂ * ee L z L.ω₂ * G z) :
    ∀ ω ∈ L.lattice, ∀ z, G (z + ω) = F.thetaZeroCharacter L ω₀ ω * ee L z ω * G z := by
  have hle : L.lattice ≤ AddSubgroup.toIntSubmodule (eqGroup L ω₀ G) := by
    unfold PeriodPair.lattice
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact ⟨L.ω₁_mem_lattice, h1⟩
    · exact ⟨L.ω₂_mem_lattice, h2⟩
  intro ω hω
  exact (hle hω).2
end Formalism.L2.Th1.F2
