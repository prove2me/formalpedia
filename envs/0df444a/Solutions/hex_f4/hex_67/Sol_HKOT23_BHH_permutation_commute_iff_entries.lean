-- Prove2me | solution 1 for HKOT23.BHH.permutation_commute_iff_entries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:53.58283+00:00
-- url     : https://prove2.me/submissions/519dcbc9-e6e7-49c1-93aa-0aebe8455f04

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_70.hex_2b.Thm_HKOT23_BHH_permutation_mul_matrix
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)





theorem matrix_mul_permutation {d r : ℕ} (π : Equiv.Perm (Fin r))
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) (i j : Fin r → Fin d) :
    (M*permutationOp d r π) i j=M i (j ∘ π.symm) := by
  classical
  simp only [Matrix.mul_apply,permutationOp,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem solution {d r : ℕ} (π : Equiv.Perm (Fin r))
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ) :
    Commute (permutationOp d r π) M ↔
      ∀ i j,M (i ∘ π) (j ∘ π)=M i j := by
  constructor
  · intro h i j
    have hh := congrArg (fun A : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ => A i (j ∘ π)) h.eq
    simpa only [HKOT23.BHH.permutation_mul_matrix,HKOT23.BHH.matrix_mul_permutation,
      Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hh
  · intro h
    apply (commute_iff_eq _ _).mpr
    ext i j
    rw [HKOT23.BHH.permutation_mul_matrix,HKOT23.BHH.matrix_mul_permutation]
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using
      h i (j ∘ π.symm)
