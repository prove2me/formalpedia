-- Prove2me | solution 1 for PI.FinKW.LocTo.mem_local_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:50:21.847041+00:00
-- url     : https://prove2.me/submissions/017d26f3-d898-40d8-853a-23673be52c74

import Mathlib
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_e5.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_MemLocFrom
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Theorems.hex_7f.hex_27.Thm_PI_FinKW_LocTo_psiV_inclE
import Theorems.hex_c3.hex_4b.Thm_PI_FinKW_LocTo_intAf_le_mulSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FinKW PI.FinKW.LocTo
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.MainNotions.S (AutInst)
namespace PI.FinKW.LocTo
theorem _root_.solution : PI.FinKW.MemLocTo := by
  intro I x hx v
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    have heq : PI.FinKW.vecV I v (fun i => Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) ((l : Fin I.n → I.E) i)) =
        Formalism.L2.SG.Sub.ratV (F := I.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv I.F v) (l : Fin I.n → I.E) := by
      funext i
      exact psiV_inclE I v _
    rw [heq]
    exact Submodule.subset_span ⟨l, l.2, rfl⟩
  | zero =>
    have h0 : PI.FinKW.vecV I v 0 = 0 := by
      funext i
      exact map_zero _
    rw [h0]
    exact zero_mem _
  | add a b _ _ ha hb =>
    have h0 : PI.FinKW.vecV I v (a + b) = PI.FinKW.vecV I v a + PI.FinKW.vecV I v b := by
      funext i
      exact map_add _ _ _
    rw [h0]
    exact add_mem ha hb
  | smul c y _ hy =>
    have h0 : PI.FinKW.vecV I v (c • y) = psiV I v (c : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) • PI.FinKW.vecV I v y := by
      funext i
      exact map_mul _ _ _
    rw [h0]
    exact intAf_le_mulSet I v c.2 _ hy
end PI.FinKW.LocTo
