-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.borel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:25.298916+00:00
-- url     : https://prove2.me/submissions/01eb852f-6eed-4361-90d0-8e5c7300d02e

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Theorems.hex_61.hex_d8.Thm_Formalism_UG_P_spherical_upper_iff
import Theorems.hex_a4.hex_6f.Thm_Formalism_UG_P_spherical_upper_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution (b c : GU σ n) (hb : IsBorelU b) (hc : IsBorelU c) : IsBorelU (b * c) := by
  refine (P.spherical_upper_iff _).2 ?_
  rw [Subgroup.coe_mul]
  exact P.spherical_upper_mul _ _ ((P.spherical_upper_iff _).1 hb) ((P.spherical_upper_iff _).1 hc)
end GlobalTheory.CompanionTheory.SwapRoot
