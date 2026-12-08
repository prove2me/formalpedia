-- Prove2me | solution 3 for MassDataIdxSteps.psiV_ite_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:46:46.799051+00:00
-- url     : https://prove2.me/submissions/b26e52d8-5144-4f8b-8efa-3afb3cb7967a

import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
import Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
theorem solution (c : Prop) [Decidable c] :
    θ (PI.FinKW.psiV X.B.I p.1 (if c then 1 else 0)) = if c then 1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PI.FinKW.psiV; try unfold X.B.I; first | rfl | simp_all | ring | omega | grind | aesop)
