-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_equivariance_first_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:10.985821+00:00
-- url     : https://prove2.me/submissions/0109e628-b621-491c-900f-2e1ccb4e35c8

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Definitions.hex_91.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceFirstVector
import Theorems.hex_fd.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_unitH_UH
import Theorems.hex_74.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW_N
import Theorems.hex_60.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S2_omW__N_5b0f143d9f47
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_e6.hex_a8.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_uw_unit
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
import Theorems.hex_38.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_omW_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open S2
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution : GeomEqvNu := by
  intro k r z z' _ hz hz' h hh n hn h' hh' n' hn' g hg
  have hy : h⁻¹ * n⁻¹ * g * n' * h' = h⁻¹ * (n⁻¹ * g * n') * h' := by simp only [Matrix.mul_assoc]
  have hhi := WeylGroupFacts.uw_inv hh
  have hhi' := WeylGroupFacts.uw_inv hh'
  have hni := WeylGroupFacts.mem_n_inv hn
  have hu : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h (RankOneEmbeddings.In.uw_unit hh)
  have hu' : h' * h'⁻¹ = 1 := Matrix.mul_nonsing_inv h' (RankOneEmbeddings.In.uw_unit hh')
  constructor
  · show unitH k r (omW k r z z' g) = h *ᵥ unitH k r (omW k r z z' (h⁻¹ * n⁻¹ * g * n' * h'))
    rw [hy, omW_UW hz hhi hh', omW_N hz hz' hni hn', unitH_UH hhi.1, Matrix.mulVec_mulVec, hu,
      Matrix.one_mulVec]
  · show unitH k r (omW' k r z z' g) = h' *ᵥ unitH k r (omW' k r z z' (h⁻¹ * n⁻¹ * g * n' * h'))
    rw [hy, omW'_UW hz hz' hhi hh', omW'_N hz hz' hni hn' hg.1, unitH_UH hhi'.1, Matrix.mulVec_mulVec,
      hu', Matrix.one_mulVec]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
