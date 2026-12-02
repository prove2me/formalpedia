-- Prove2me | solution 1 for HKOT23.BHH.registerEmbedding_preserves_generation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-01T22:57:06.959596+00:00
-- url     : https://prove2.me/submissions/9851aa32-db7c-4247-a0b1-3c7da840be8e

import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem registerEmbeddingHom_trans {k m n : ℕ}
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) :
    registerEmbeddingHom w (registerEmbeddingHom u U)=registerEmbeddingHom (u.trans w) U := by
  exact Subtype.ext (Thm49Primitives.embedOp_embedOp U.val u w)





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

theorem solution {m n : ℕ} (w : Fin m ↪ Fin n) :
    HKOT23.BHH.smallGateGeneratedGroup m ≤ (HKOT23.BHH.smallGateGeneratedGroup n).comap (HKOT23.BHH.registerEmbeddingHom w) := by
  apply (Subgroup.closure_le _).mpr
  rintro U ⟨k,hk,hk2,V,u,rfl⟩
  change HKOT23.BHH.registerEmbeddingHom w (HKOT23.BHH.registerEmbeddingHom u V) ∈ HKOT23.BHH.smallGateGeneratedGroup n
  rw [HKOT23.BHH.registerEmbeddingHom_trans]
  exact HKOT23.BHH.small_gate_mem_generated hk hk2 V (u.trans w)
