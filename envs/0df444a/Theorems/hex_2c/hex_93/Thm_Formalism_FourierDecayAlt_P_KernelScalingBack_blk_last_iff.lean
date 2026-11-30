-- Prove2me | Theorems.hex_2c.hex_93.Thm_Formalism_FourierDecayAlt_P_KernelScalingBack_blk_last_iff
-- name    : Formalism.FourierDecayAlt.P.KernelScalingBack.blk_last_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:24:35.33861+00:00
-- url     : https://prove2.me/theorems/2c938b4a-b6aa-4196-b2b7-4a8c865f3c6a
-- title:
--   Kernel Scaling Back: blk last iff
-- statement:
--   The Kernel Scaling Back construction uses the blk last iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KernelScalingBack.lean#L350-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/KernelScalingBack.lean#L350-L361

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_68.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ColumnOperationTripleForm
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_08.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LatticeAverageIdentity
import Definitions.hex_49.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelScalingBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.KernelScalingBack
variable {K : Type} [CommRing K] (R : Subring K)

theorem Formalism.FourierDecayAlt.P.KernelScalingBack.blk_last_iff (l : List ℕ) (s j : ℕ) (hj : j < (l ++ [s]).sum) :
    blk (l ++ [s]) j = l.length ↔ l.sum ≤ j := by sorry
