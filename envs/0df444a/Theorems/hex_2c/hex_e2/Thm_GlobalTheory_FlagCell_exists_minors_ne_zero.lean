-- Prove2me | Theorems.hex_2c.hex_e2.Thm_GlobalTheory_FlagCell_exists_minors_ne_zero
-- name    : GlobalTheory.FlagCell.exists_minors_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:08.078244+00:00
-- url     : https://prove2.me/theorems/2ce2c406-330f-575c-b0fd-36836ffd5872
-- title:
--   Flag Cell: exists minors ne zero
-- statement:
--   The Flag Cell construction uses the exists minors ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsNonzeroAe.lean#L46-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsNonzeroAe.lean#L46-L102

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactor
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsNonzeroAe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell

theorem GlobalTheory.FlagCell.exists_minors_ne_zero {m : ℕ} (h : Matrix (Fin m) (Fin m) ℂ) (hh : IsUnit h.det) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ l : Fin (m + 1),
      (A.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det ≠ 0 ∧
      ((h * A).submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det ≠ 0 := by sorry
