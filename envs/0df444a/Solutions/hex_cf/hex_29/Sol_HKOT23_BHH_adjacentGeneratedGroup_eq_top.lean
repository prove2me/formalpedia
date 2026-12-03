-- Prove2me | solution 1 for HKOT23.BHH.adjacentGeneratedGroup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:18:20.143003+00:00
-- url     : https://prove2.me/submissions/74659d63-1592-4255-aa1f-a6fcf58d6c94

import Definitions.hex_4f.hex_1f.Def_HKOT23Verified_HKOT23AdjacentGenerationReduction
import Definitions.hex_d6.hex_94.Def_HKOT23Verified_HKOT23AdjacentQubitGeneration
import Definitions.hex_9f.hex_19.Def_HKOT23Verified_HKOT23AdjacentUniversality
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_44.hex_99.Thm_HKOT23_BHH_adjacentQubitGeneratedGroup_eq_top
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH



theorem reindexUnitaryHom_surjective {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    Function.Surjective (reindexUnitaryHom e) := by
  intro U
  refine ⟨reindexUnitaryHom e.symm U,?_⟩
  apply Subtype.ext
  ext i j
  change U.val (e (e.symm i)) (e (e.symm j))=U.val i j
  simp

theorem reindex_adjacent_gate {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U : Matrix.unitaryGroup (Qubits 2) ℂ) :
    reindexUnitaryHom (bitsEquivFin b) (registerEmbeddingHom (adjacentWires hb edge) U)=
      localEmbeddedUnitary hb edge (reindexUnitaryHom (bitsEquivFin 2) U) := by
  classical
  have hg : (localGate (reindexUnitaryHom (bitsEquivFin 2) U)).mat=U.val := by
    ext x y
    change U.val ((bitsEquivFin 2).symm (bitsEquivFin 2 x))
      ((bitsEquivFin 2).symm (bitsEquivFin 2 y))=U.val x y
    simp
  apply Subtype.ext
  ext i j
  change embedOp U.val (adjacentWires hb edge) ((bitsEquivFin b).symm i) ((bitsEquivFin b).symm j)=
    embedOp (localGate (reindexUnitaryHom (bitsEquivFin 2) U)).mat (adjacentWires hb edge)
      ((bitsEquivFin b).symm i) ((bitsEquivFin b).symm j)
  rw [hg]





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) : HKOT23.BHH.adjacentGeneratedGroup hb=⊤ := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n,b=n+2 := ⟨b-2,by omega⟩
  let F := HKOT23.BHH.reindexUnitaryHom (bitsEquivFin (n+2))
  have hle : HKOT23.BHH.adjacentQubitGeneratedGroup (b := n+2) hb ≤
      (HKOT23.BHH.adjacentGeneratedGroup hb).comap F := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨edge,U⟩,rfl⟩
    change F (HKOT23.BHH.registerEmbeddingHom (HKOT23.BHH.adjacentWires hb edge) U) ∈ HKOT23.BHH.adjacentGeneratedGroup hb
    rw [show F=HKOT23.BHH.reindexUnitaryHom (bitsEquivFin (n+2)) from rfl,HKOT23.BHH.reindex_adjacent_gate]
    exact Subgroup.subset_closure ⟨(edge,HKOT23.BHH.reindexUnitaryHom (bitsEquivFin 2) U),rfl⟩
  rw [HKOT23.BHH.adjacentQubitGeneratedGroup_eq_top] at hle
  apply top_unique
  intro U _
  obtain ⟨V,rfl⟩ := HKOT23.BHH.reindexUnitaryHom_surjective (bitsEquivFin (n+2)) U
  exact hle (Subgroup.mem_top V)
