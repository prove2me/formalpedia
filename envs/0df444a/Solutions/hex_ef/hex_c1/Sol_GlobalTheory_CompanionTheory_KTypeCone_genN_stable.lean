-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.genN_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:49.061271+00:00
-- url     : https://prove2.me/submissions/baa2f111-5745-4931-8edb-b794dc5d2a7c

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {A : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W)} {z y : 𝐘}
    {q : Module.End ℂ V × Module.End ℂ W} (hq : q ∈ A) (hy : y ∈ genN A z) : dsum q y ∈ genN A z := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨q * p, mul_mem hq hp, by rw [map_mul]; rfl⟩
end GlobalTheory.CompanionTheory.KTypeCone
