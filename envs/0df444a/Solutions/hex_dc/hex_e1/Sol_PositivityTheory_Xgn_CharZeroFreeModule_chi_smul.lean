-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:05:35.91626+00:00
-- url     : https://prove2.me/submissions/c1d137f1-87bb-4f14-b0b5-49ec95a8d2a7

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
variable (k : Type) [Field k]
variable {k}
variable {M N : Type} [AddCommGroup M] [Module k M] [Module k[X] M]
    [IsScalarTower k k[X] M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module k[X] N]
    [IsScalarTower k k[X] N] [FiniteDimensional k N]
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution (m : M) : chi k M • m = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lsmul k k M (X : k[X]))
  rw [Polynomial.aeval_algHom_apply, aeval_X_left_apply] at h
  exact congrArg (fun f => f m) h
end PositivityTheory.Xgn.CharZeroFreeModule
