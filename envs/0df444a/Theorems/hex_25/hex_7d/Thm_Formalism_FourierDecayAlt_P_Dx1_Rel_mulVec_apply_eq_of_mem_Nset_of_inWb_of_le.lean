-- Prove2me | Theorems.hex_25.hex_7d.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_mulVec_apply_eq_of_mem_Nset_of_inWb_of_le
-- name    : Formalism.FourierDecayAlt.P.Dx1.Rel.mulVec_apply_eq_of_mem_Nset_of_inWb_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:46:25.61606+00:00
-- url     : https://prove2.me/theorems/257d537a-990a-44ea-b4fa-c957c32fd79c
-- title:
--   Rel: mul Vec apply eq of mem Nset of in Wb of le
-- statement:
--   The Rel construction uses the mul Vec apply eq of mem Nset of in Wb of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L1569-L1584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L1569-L1584

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.Dx1.Rel.mulVec_apply_eq_of_mem_Nset_of_inWb_of_le (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (ρ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hρ : ρ ∈ Nset k r)
    (j : Fin (2 * r + k + 1)) (hj : r ≤ j.val) : (ρ *ᵥ z) j = z j := by sorry
