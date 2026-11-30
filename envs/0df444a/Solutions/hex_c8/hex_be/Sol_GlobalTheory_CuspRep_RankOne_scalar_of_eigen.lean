-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.scalar_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:17.63994+00:00
-- url     : https://prove2.me/submissions/3c621c6d-2cce-4597-88ab-e652b949f42e

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution {a : ℕ} (π : CuspSub E a) (T : Module.End ℂ (Sm E a)) (hT : ∀ o, Commute T (act o))
    {φ : Sm E a} (hφ : φ ∈ π.V) (h0 : φ ≠ 0) {c : ℂ} (h : T φ = c • φ) : ∀ ψ ∈ π.V, T ψ = c • ψ := by
  have hs : IsStable (π.V ⊓ T.eigenspace c) := fun o ψ hψ =>
    ⟨π.stable o ψ hψ.1, Module.End.mem_eigenspace_iff.2 (by
      have h1 : T (act o ψ) = act o (T ψ) := LinearMap.congr_fun (hT o).eq ψ
      rw [h1, Module.End.mem_eigenspace_iff.1 hψ.2, map_smul])⟩
  rcases π.irred _ inf_le_left hs with h1 | h1
  · exact absurd (h1 ▸ (⟨hφ, Module.End.mem_eigenspace_iff.2 h⟩ : φ ∈ π.V ⊓ T.eigenspace c) : φ ∈ (⊥ : Submodule ℂ _)) h0
  · intro ψ hψ
    exact Module.End.mem_eigenspace_iff.1 (h1.ge hψ).2
end GlobalTheory.CuspRep.RankOne
