-- Prove2me | solution 1 for QseriesFormalization.Ch10.PrimeFinAtom.mem_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:52:12.307124+00:00
-- url     : https://prove2.me/submissions/2d910111-44a5-4ae8-a18e-16a7a8e18972

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Theorems.hex_29.hex_e0.Thm_QseriesFormalization_Ch10_beta_mem_L


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom
namespace QseriesFormalization.Ch10.PrimeFinAtom
theorem _root_.solution {N : Nat} (a : PrimeFinAtom N) : InL a.beta := by
  exact beta_mem_L _ _
end QseriesFormalization.Ch10.PrimeFinAtom
