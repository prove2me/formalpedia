-- Prove2me | Theorems.hex_3b.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_inv_w1_mul_mulVec_of_inWb
-- name    : Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.inv_w1_mul_mulVec_of_inWb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:09.783485+00:00
-- url     : https://prove2.me/theorems/3bb667bc-f9c8-5336-b1a4-3e7112628244
-- title:
--   Capelli Expansion Lemmas: inv w1 mul mul Vec of in Wb
-- statement:
--   The Capelli Expansion Lemmas construction uses the inv w1 mul mul Vec of in Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRStepA.lean#L19-L26

import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_5d.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPTop
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_88.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepA
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.inv_w1_mul_mulVec_of_inWb (l : Fin r) {a : ℂ} (ha : a ≠ 0) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (g : Mx k r) :
    (w1 k r l a * g)⁻¹ *ᵥ z = g⁻¹ *ᵥ z := by sorry
