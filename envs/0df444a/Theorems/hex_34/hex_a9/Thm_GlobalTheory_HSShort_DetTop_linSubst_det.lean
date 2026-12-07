-- Prove2me | Theorems.hex_34.hex_a9.Thm_GlobalTheory_HSShort_DetTop_linSubst_det
-- name    : GlobalTheory.HSShort.DetTop.linSubst_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:05:25.557027+00:00
-- url     : https://prove2.me/theorems/34a98d96-e718-51c3-aa29-9d85034bd451
-- title:
--   Det Top: lin Subst det
-- statement:
--   The Det Top construction uses the lin Subst det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeGeHeightPolynomialVectorsDet.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDegreeGeHeightPolynomialVectorsDet.lean#L28-L33

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
import Definitions.hex_9d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffDetMemSpanDetIntegralPolynomialVectorsStatement
import Definitions.hex_9c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdealStatement
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HadamardIneqComplexCombinationsBasisStatement
import Definitions.hex_bb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeGeHeightPolynomialVectorsDet
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.DetTop

theorem GlobalTheory.HSShort.DetTop.linSubst_det {F : Type} [Field F] {B N n d : ℕ} (w : Matrix (Fin N) (Fin n) F)
    (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin B × Fin N) F)) :
    linSubst w P.det = (P.map (linSubst w)).det := by sorry
