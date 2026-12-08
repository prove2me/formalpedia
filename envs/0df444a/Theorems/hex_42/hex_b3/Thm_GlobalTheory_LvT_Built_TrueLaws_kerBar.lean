-- Prove2me | Theorems.hex_42.hex_b3.Thm_GlobalTheory_LvT_Built_TrueLaws_kerBar
-- name    : GlobalTheory.LvT.Built.TrueLaws.kerBar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:01:59.412487+00:00
-- url     : https://prove2.me/theorems/42b36381-2d98-583e-91f7-71db02994ee6
-- title:
--   True Laws: ker Bar
-- statement:
--   The True Laws construction uses the ker Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueChainKernelsBoundConjugatePrimePlaces.lean#L19-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TrueChainKernelsBoundConjugatePrimePlaces.lean#L19-L63

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_ed.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubAddLeSpread
import Definitions.hex_bc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleAdjointRationalPointPadicMatrix
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemHomAtGmap
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatStepOfChThOk
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
open _root_.Formalism.L2.Col
attribute [local instance] GlobalTheory.LvT.Built.TrueLaws.starFields

theorem GlobalTheory.LvT.Built.TrueLaws.kerBar : GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable.JetMoments → GlobalTheory.Published.InducedSimpleLowestAlcove → ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι), _root_.Formalism.L2.Col.ChTh.Ok (Ch := I.Ch) (I.cst a) (chTh (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2)) → ∀ i, i < B.R.m → Dat.KerBar (B := dat I l Z u a) (i := i) (kAt (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u i) := by sorry
