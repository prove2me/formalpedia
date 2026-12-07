-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.vm_shift_cancels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:26:51.822722+00:00
-- url     : https://prove2.me/submissions/9f448398-f24b-4e9e-9613-443bf0efbd9d

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumAltSignRange
import Theorems.hex_87.hex_b4.Thm_GlobalTheory_TwV_Xc_vm_eq_of_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
namespace GlobalTheory.TwV.Xc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (v : X.Pl) (l : ℕ) (e : Fin (X.G.P.n' v) → ℤ) (k : ℤ),
    (∀ s, X.w v l s = e s - k) → X.vm v l = ∑ s : Fin (X.G.P.n' v), (if IsOddPos s then -1 else 1) * e s :=
  fun p _ X v l e k hk => vm_eq_of_shift p X v l e k hk
end GlobalTheory.TwV.Xc
