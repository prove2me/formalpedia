-- Prove2me | Theorems.hex_0f.hex_da.Thm_GlobalTheory_DiaTheta_decoratedPoint_move_diamondOperator_eq
-- name    : GlobalTheory.DiaTheta.decoratedPoint_move_diamondOperator_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:44:34.804815+00:00
-- url     : https://prove2.me/theorems/0fdadbe3-6447-56db-8331-aaec7498d8c7
-- title:
--   Dia Theta: decorated Point move diamond Operator eq
-- statement:
--   The Dia Theta construction uses the decorated Point move diamond Operator eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DecoratedPointMoveDiamondOperatorEq.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DecoratedPointMoveDiamondOperatorEq.lean#L12-L15

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_c5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DecoratedLatticePointMoveDiamond
import Definitions.hex_76.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DecoratedPointMoveDiamondOperatorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.DiaTheta

theorem GlobalTheory.DiaTheta.decoratedPoint_move_diamondOperator_eq {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n} (p : PtY ST SG Q y) (P : ST)
    (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) :
    p.mv (DecoSet.dia1 P a p.1.1.deco) = ⟨(⟨(DecoSet.dia1 P a p.1.1.deco, p.1.1.1.2), p.1.1.2⟩, p.1.2), p.2⟩ := by sorry
