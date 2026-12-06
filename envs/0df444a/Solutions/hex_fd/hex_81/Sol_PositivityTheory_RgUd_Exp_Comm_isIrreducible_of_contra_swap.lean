-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Comm.isIrreducible_of_contra_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:13.223893+00:00
-- url     : https://prove2.me/submissions/8292ec7d-6c20-40ab-9d7c-a732a13f1018

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_7c.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_comp_invT_equiv_contra
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_extTensor_swap
import Theorems.hex_f1.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
import Theorems.hex_0b.hex_c1.Thm_PositivityTheory_RgUd_Exp_Comm_isIrreducible_comp_invT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix Formalism.L2.DIV GlobalTheory.FiniteGL GlobalTheory.PRep
open scoped TensorProduct
namespace GlobalTheory.Parabolic
section General
variable {G H : Type} [Group G] [Group H] {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
end General
end GlobalTheory.Parabolic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped TensorProduct
open GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {r t N : ℕ} {V W X Y : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W)
    (hAa : IsAdmissible A) (hAi : A.IsIrreducible) (hBa : IsAdmissible B) (hBi : B.IsIrreducible)
    (h : r + t = N) (h' : t + r = N)
    (ρX : Representation ℂ (GL (Fin N) k) X) (ρY : Representation ℂ (GL (Fin N) k) Y)
    (eX : ρX.Equiv (ind₂ (stdSum h) (extTensor A B)))
    (eY : (ind₂ (stdSum h') (extTensor (contra B) (contra A))).Equiv ρY)
    (hX : ρX.IsIrreducible) : ρY.IsIrreducible := by
  obtain ⟨κ⟩ := ind₂_swap_equiv_comp_invT (k := k) (stdSum h) (stdSum h') (extTensor A B)
  obtain ⟨τ⟩ := nonempty_extTensor_swap A B
  obtain ⟨ga⟩ := nonempty_comp_invT_equiv_contra A hAa hAi
  obtain ⟨gb⟩ := nonempty_comp_invT_equiv_contra B hBa hBi
  exact GlobalTheory.Parabolic.isIrreducible_of_equiv
    (((compEquiv eX _).trans κ.symm).trans ((ind₂Equiv _ (τ.trans (extTensorCongr gb ga))).trans eY))
    (isIrreducible_comp_invT _ hX)
