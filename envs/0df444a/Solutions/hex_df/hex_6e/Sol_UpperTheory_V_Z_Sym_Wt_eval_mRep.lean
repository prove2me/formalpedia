-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.eval_mRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:38:09.956916+00:00
-- url     : https://prove2.me/submissions/6ad7d7b3-d1b4-41dd-930c-a4f4d40af0a4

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
variable {K : Type} {d : ℕ}
variable [Fintype K]
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (n : K → ℕ) (g : K → GL (Fin d) ℂ) (P : MH d n) (x : K × Fin d → ℂ) :
    eval x (mRep d n g P).1 = eval (act g x) P.1 := eval_sbs g x P.1
end UpperTheory.V.Z.Sym.Wt
