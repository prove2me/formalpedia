-- Prove2me | solution 1 for GlobalTheory.T.iwahori_double_coset_torus_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:34:59.427585+00:00
-- url     : https://prove2.me/submissions/1c537b93-5e17-4c1f-85d6-a66d3c8b7862

import Mathlib
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotentStatement
import Theorems.hex_19.hex_b3.Thm_GlobalTheory_CompanionTheory_IwJac_iwahori_mul_tor_mul_iwahori
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ϖ : kˣ), ord k ϖ = 1 → ∀ x : Fin n → ℤ, StrictAnti x → ∀ a ∈ iwahori k (Fin n), ∀ b ∈ iwahori k (Fin n), ∃ m ∈ nO k n, ∃ c ∈ iwahori k (Fin n), a * tor ϖ x * b = m * tor ϖ x * c := by
  first | exact @GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori | exact GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori | (intros; apply GlobalTheory.CompanionTheory.IwJac.iwahori_mul_tor_mul_iwahori <;> assumption)
end _root_.GlobalTheory.T
