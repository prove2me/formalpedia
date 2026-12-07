-- Prove2me | solution 1 for GlobalTheory.LvT.TrueStep0.ulist_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:52.213897+00:00
-- url     : https://prove2.me/submissions/4d9aab06-4e39-4755-bfa2-f45c75ad1afb

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumns
import Theorems.hex_63.hex_5c.Thm_GlobalTheory_LvT_TrueStep0_uop_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TrueStep0
open GlobalTheory.LvT.StartTie GlobalTheory.Mem.Col2.ClsZero
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.TrueStep0
theorem _root_.solution (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι)
    (ls : List (tw (I.tw l l0 Z) u a).A.vT) {φ : Fn (tw (I.tw l l0 Z) u a) 0} (hφ : φ ∈ (tw (I.tw l l0 Z) u a).fm.Fi 0) :
    Ulist (tw (I.tw l l0 Z) u a) ls φ ∈ (tw (I.tw l l0 Z) u a).fm.Fi 0 := by
  induction ls with
  | nil => exact hφ
  | cons v ls ih => exact uop_mem l l0 Z u a v ih
end GlobalTheory.LvT.TrueStep0
