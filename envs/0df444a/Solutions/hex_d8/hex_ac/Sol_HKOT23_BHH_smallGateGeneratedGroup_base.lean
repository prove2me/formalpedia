-- Prove2me | solution 1 for HKOT23.BHH.smallGateGeneratedGroup_base
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-01T22:57:07.645868+00:00
-- url     : https://prove2.me/submissions/e47c7305-24f4-4fc9-8572-89422a7bb402

import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH





theorem registerEmbeddingHom_refl {b : ℕ} (U : Matrix.unitaryGroup (Qubits b) ℂ) :
    registerEmbeddingHom (Function.Embedding.refl (Fin b)) U=U := by
  classical
  apply Subtype.ext
  ext x y
  simp [registerEmbeddingHom,embedOp,Function.comp_def]



theorem small_gate_mem_generated {k b : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin b) :
    registerEmbeddingHom w U ∈ smallGateGeneratedGroup b := by
  exact Subgroup.subset_closure ⟨k,hk,hk2,U,w,rfl⟩





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {b : ℕ} (hb : 1 ≤ b) (hb2 : b ≤ 2) :
    HKOT23.BHH.smallGateGeneratedGroup b=⊤ := by
  apply top_unique
  intro U _
  have h := HKOT23.BHH.small_gate_mem_generated hb hb2 U (Function.Embedding.refl (Fin b))
  rwa [HKOT23.BHH.registerEmbeddingHom_refl] at h
