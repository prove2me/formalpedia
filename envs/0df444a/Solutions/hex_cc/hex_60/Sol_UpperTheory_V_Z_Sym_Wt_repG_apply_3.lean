-- Prove2me | solution 3 for UpperTheory.V.Z.Sym.Wt.repG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:45.444799+00:00
-- url     : https://prove2.me/submissions/16968617-ff14-456d-88e4-cffd3dd27a96

import Mathlib
import Definitions.hex_6c.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_RepGApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {I : Type} {d : ℕ}
variable [Fintype I]
theorem solution (j : ℕ) (g : I → GL (Fin 3) ℂ) (P : VG I j) (S : I → Bool) : repG I j g P S = biRep 3 (dg j S) g (P S) := by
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
  | (try unfold repG; try unfold biRep; first | rfl | simp_all | ring | omega | grind | aesop)
