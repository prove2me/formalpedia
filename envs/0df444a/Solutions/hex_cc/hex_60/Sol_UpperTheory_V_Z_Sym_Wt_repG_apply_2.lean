-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Wt.repG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:54.331369+00:00
-- url     : https://prove2.me/submissions/a8285058-a7fb-4d91-9baa-903bf4e0dcc0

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
  rfl
