-- Prove2me | solution 1 for GlobalTheory.GLSlice.rel_aeval_qdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:04.152319+00:00
-- url     : https://prove2.me/submissions/dabdea59-19cb-4f2b-ab57-66f4cc0040fa

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_CuspRep_map_qdet
import Theorems.hex_37.hex_25.Thm_GlobalTheory_LeviHC_MidBlock_qdet_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
namespace GlobalTheory.GLSlice
theorem _root_.solution (Γ : Submodule ℂ (M × N)) {n : ℕ} (A : Fin n → Fin n → Module.End ℂ M)
    (B : Fin n → Fin n → Module.End ℂ N) (h : ∀ i j, ∀ x ∈ Γ, (A i j x.1, B i j x.2) ∈ Γ) (u : ℂ)
    (P : Polynomial ℂ) : ∀ x ∈ Γ, (Polynomial.aeval (Formalism.REAL.qdet A u) P x.1,
      Polynomial.aeval (Formalism.REAL.qdet B u) P x.2) ∈ Γ := by
  let T : Subalgebra ℂ (Module.End ℂ M × Module.End ℂ N) :=
    { carrier := {z | ∀ x ∈ Γ, (z.1 x.1, z.2 x.2) ∈ Γ}
      mul_mem' := fun hz hw x hx => hz _ (hw x hx)
      add_mem' := fun hz hw x hx => Γ.add_mem (hz x hx) (hw x hx)
      algebraMap_mem' := fun c x hx => Γ.smul_mem c hx }
  have h1 : Formalism.REAL.qdet (fun i j => (A i j, B i j)) u ∈ T := GlobalTheory.LeviHC.MidBlock.qdet_mem T h u
  have h2 : Polynomial.aeval (Formalism.REAL.qdet (fun i j => (A i j, B i j)) u) P ∈ T :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 h1) (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  have e1 := Polynomial.aeval_algHom_apply (AlgHom.fst ℂ (Module.End ℂ M) (Module.End ℂ N))
    (Formalism.REAL.qdet (fun i j => (A i j, B i j)) u) P
  have e2 := Polynomial.aeval_algHom_apply (AlgHom.snd ℂ (Module.End ℂ M) (Module.End ℂ N))
    (Formalism.REAL.qdet (fun i j => (A i j, B i j)) u) P
  rw [map_qdet] at e1 e2
  intro x hx
  have h3 := h2 x hx
  change ((AlgHom.fst ℂ _ _ _ : Module.End ℂ M) x.1, (AlgHom.snd ℂ _ _ _ : Module.End ℂ N) x.2) ∈ Γ at h3
  rw [← e1, ← e2] at h3
  exact h3
end GlobalTheory.GLSlice
