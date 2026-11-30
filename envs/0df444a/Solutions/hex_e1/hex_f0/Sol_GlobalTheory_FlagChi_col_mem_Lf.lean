-- Prove2me | solution 1 for GlobalTheory.FlagChi.col_mem_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:56:53.339014+00:00
-- url     : https://prove2.me/submissions/4857cdef-7e67-4795-b5b1-76850b8dea01

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_5a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumMod
import Theorems.hex_06.hex_3b.Thm_GlobalTheory_FlagChi_hatL_eq_Lf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagChi
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagChi
theorem _root_.solution (I : AutInst) {β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (hβ : IsFrame β I.L) (j : Fin I.n) :
    colOf I β j ∈ I.Lf := by
  rw [← hatL_eq_Lf]
  refine (hβ _).2 fun i => ?_
  show (((β⁻¹ : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) *
      (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F))) i j ∈ _
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _
end GlobalTheory.FlagChi
