-- Prove2me | Theorems.hex_1a.hex_61.Thm_GlobalTheory_WachRoots_lev_eq_exp
-- name    : GlobalTheory.WachRoots.lev_eq_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:17:33.909655+00:00
-- url     : https://prove2.me/theorems/1a616b2e-6e31-58a3-b508-246a41adaf9a
-- title:
--   Wach Roots: lev eq exp
-- statement:
--   The Wach Roots construction uses the lev eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L343-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixFrameAtPrimitiveRootFactor.lean#L343-L352

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open GlobalTheory.AdmLoc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l} {f : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) f)

theorem GlobalTheory.WachRoots.lev_eq_exp (i : ZMod f) (ζ : ↥(OL LL)) (hζ : IsPrimitiveRoot (ζ : ↥LL.1) l) (jj : (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧)
    (hj : IsExpAt (OL LL).val.toRingHom ζ jj) (a : LetA ↥(OL LL) f) : W.lev i (ζ : ↥LL.1) a = jj (a i) := by sorry
