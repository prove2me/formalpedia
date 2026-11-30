-- Prove2me | solution 1 for ColomboGeneralK2.Odd.pairTuplePerm_smul_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:24.810352+00:00
-- url     : https://prove2.me/submissions/42d012cf-ee99-45a8-bd4b-dfbf05f608c2

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat}
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    (z : (Fin m → Real) × (Fin m → Real)) :
    (g • z).2 = g.2 • z.2 := rfl
end ColomboGeneralK2.Odd
