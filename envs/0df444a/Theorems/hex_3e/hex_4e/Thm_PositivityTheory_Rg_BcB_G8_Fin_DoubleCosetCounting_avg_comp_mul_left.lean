-- Prove2me | Theorems.hex_3e.hex_4e.Thm_PositivityTheory_Rg_BcB_G8_Fin_DoubleCosetCounting_avg_comp_mul_left
-- name    : PositivityTheory.Rg.BcB.G8.Fin.DoubleCosetCounting.avg_comp_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:08:40.781634+00:00
-- url     : https://prove2.me/theorems/3e4e2d6d-9f3e-5f64-b19e-8e03c47a9390
-- title:
--   Double Coset Counting: avg comp mul left
-- statement:
--   The Double Coset Counting construction uses the avg comp mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/EulerFactorLevels/DcCount.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/EulerFactorLevels/DcCount.lean#L15-L36

import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetRegroupCommutativeStatement
import Definitions.hex_59.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_DcCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin PositivityTheory.Rg.BcB.G8.Fin.DoubleCosetCounting
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin

theorem PositivityTheory.Rg.BcB.G8.Fin.DoubleCosetCounting.avg_comp_mul_left {H : Type} [Group H] (u : H → ℂ) (h : H) : avg (fun y => u (h * y)) = avg u := by sorry
