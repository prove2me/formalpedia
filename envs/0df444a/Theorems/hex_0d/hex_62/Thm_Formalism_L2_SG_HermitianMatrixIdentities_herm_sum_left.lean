-- Prove2me | Theorems.hex_0d.hex_62.Thm_Formalism_L2_SG_HermitianMatrixIdentities_herm_sum_left
-- name    : Formalism.L2.SG.HermitianMatrixIdentities.herm_sum_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:06.497864+00:00
-- url     : https://prove2.me/theorems/0d62f159-f8c7-509b-862e-6b2db8acd6b3
-- title:
--   Hermitian Matrix Identities: herm sum left
-- statement:
--   The Hermitian Matrix Identities construction uses the herm sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HermitianMatrixIdentities.lean#L19-L27

import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_8c.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HermitianMatrixIdentities
import Theorems.hex_22.hex_83.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_left
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_herm
import Theorems.hex_a2.hex_15.Thm_PI_PolynomialProperness_CoreW_herm_sum_left
import Theorems.hex_ca.hex_3d.Thm_PI_PolynomialProperness_herm_sum_left
import Theorems.hex_e5.hex_d2.Thm_PI_StabPairsW_herm_sum_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.QuantumDeterminants
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HermitianMatrixIdentities
variable {k r : ℕ}

theorem Formalism.L2.SG.HermitianMatrixIdentities.herm_sum_left (H : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (v : ι → Fin (2 * r + k + 1) → ℂ) (w : Fin (2 * r + k + 1) → ℂ) :
    herm H (∑ i ∈ s, c i • v i) w = ∑ i ∈ s, c i * herm H (v i) w := by sorry
