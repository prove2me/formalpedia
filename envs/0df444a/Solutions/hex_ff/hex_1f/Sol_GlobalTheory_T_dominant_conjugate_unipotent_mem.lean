-- Prove2me | solution 1 for GlobalTheory.T.dominant_conjugate_unipotent_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:46:41.429484+00:00
-- url     : https://prove2.me/submissions/69fd0b28-fdf1-4055-b10b-3c7ecf7f5d4e

import Mathlib
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantConjugateUnipotentMem
import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_96.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantConjugateUnipotentMemStatement
import Theorems.hex_7b.hex_6e.Thm_GlobalTheory_CompanionTheory_SatPow_conj_unip_mem_KU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ) (t u : GU σ n), IsDiagM (t : GL (Fin n) L) → IsStrictDom (t : GL (Fin n) L) → u ∈ IwU σ n → IsUnipU u → ∀ k : ℕ, t ^ k * u * (t ^ k)⁻¹ ∈ KU σ n := by
  first | exact @GlobalTheory.CompanionTheory.SatPow.conj_unip_mem_KU | exact GlobalTheory.CompanionTheory.SatPow.conj_unip_mem_KU | (intros; apply GlobalTheory.CompanionTheory.SatPow.conj_unip_mem_KU <;> assumption)
end _root_.GlobalTheory.T
