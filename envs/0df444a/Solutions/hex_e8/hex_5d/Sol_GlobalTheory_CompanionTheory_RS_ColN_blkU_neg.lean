-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.ColN.blkU_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:06.546641+00:00
-- url     : https://prove2.me/submissions/c538d0f2-1fc0-4427-8592-81134d2a9792

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_5b.hex_3c.Thm_GlobalTheory_CompanionTheory_RS_ColN_blkU_add
import Theorems.hex_a7.hex_ff.Thm_GlobalTheory_CuspGeneric_posU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.CompanionTheory.RS.ColN
theorem _root_.solution (m : ℕ) (x : UnipotentBlockColumnIndex a m m → R) : blkU (-x) = (blkU x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← blkU_add, neg_add_cancel]
  exact posU_zero _
end GlobalTheory.CompanionTheory.RS.ColN
