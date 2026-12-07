-- Prove2me | solution 1 for GlobalTheory.T.trueChainKernels_bound_levelPrimePlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:56.434572+00:00
-- url     : https://prove2.me/submissions/83f8c208-c58a-41cd-bdff-57838aedd5eb

import Mathlib
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlaces
import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_2a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlacesStatement
import Theorems.hex_1f.hex_d0.Thm_GlobalTheory_LvT_Built_TrueLaws_kerP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.JetMoments → GlobalTheory.Published.InducedSimpleLowestAlcove → ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), _root_.Formalism.L2.Col.ChTh.Ok (Ch := I.Ch) (I.cst a) (chTh (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2)) → ∀ i, i < B.R.m → Dat.KerP (B := dat I l Z u a) (i := i) (kAt (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u i) := by
  first | exact @GlobalTheory.LvT.Built.TrueLaws.kerP | exact GlobalTheory.LvT.Built.TrueLaws.kerP | (intros; apply GlobalTheory.LvT.Built.TrueLaws.kerP <;> assumption)
end _root_.GlobalTheory.T
