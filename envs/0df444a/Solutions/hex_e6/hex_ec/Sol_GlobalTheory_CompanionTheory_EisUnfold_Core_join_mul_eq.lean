-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisUnfold.Core.join_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:59:13.397175+00:00
-- url     : https://prove2.me/submissions/6a87c3cb-57bc-4eb3-ad3c-b3cc3229b5bb

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_27.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterIntegralOrthogonalityStatement
import Definitions.hex_2c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodizationIntegralUnfoldingStatement
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfolding
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_b0.hex_62.Thm_GlobalTheory_CompanionTheory_EisUnfold_colJoin_sub
import Theorems.hex_b5.hex_f4.Thm_GlobalTheory_CompanionTheory_EisUnfold_rat_colJoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.CompanionTheory.EisUnfold.Core
variable {D : D7}
namespace GlobalTheory.CompanionTheory.EisUnfold.Core
theorem _root_.solution {m r s : ℕ} (a : Matrix (Fin (r + s)) (Fin (r + s)) D.host.E)
    (p : Matrix (Fin m) (Fin r) D.host.E) (q : Matrix (Fin m) (Fin s) D.host.E) (y : Mx D m r) :
    HMul.hMul (colJoin (rat p - y) (rat q)) (rat a) =
      rat (colJoin p q * a) + -(HMul.hMul (colJoin y (0 : Mx D m s)) (rat a) : Mx D m (r + s)) := by
  have h : colJoin (rat p - y) (rat q) = colJoin (rat p) (rat q) - colJoin y (0 : Mx D m s) := by
    rw [← colJoin_sub, sub_zero]
  rw [h, Matrix.sub_mul, rat_mul, rat_colJoin, sub_eq_add_neg]
end GlobalTheory.CompanionTheory.EisUnfold.Core
