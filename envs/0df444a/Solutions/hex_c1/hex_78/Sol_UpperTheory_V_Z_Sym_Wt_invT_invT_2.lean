-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Wt.invT_invT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:24.923279+00:00
-- url     : https://prove2.me/submissions/69fb748f-65e7-4f6b-8bfb-f5f7033bbffd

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
theorem solution {R : Type} [CommRing R] {d : ℕ} (g : GL (Fin d) R) : invT R d (invT R d g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
