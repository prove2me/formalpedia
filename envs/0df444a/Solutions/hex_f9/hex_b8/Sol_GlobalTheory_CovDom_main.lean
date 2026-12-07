-- Prove2me | solution 1 for GlobalTheory.CovDom.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:41.500199+00:00
-- url     : https://prove2.me/submissions/f75e1288-aeee-425d-b249-8d9f158533bf

import Mathlib
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_c6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentRadicalRealPointsStatement
import Definitions.hex_99.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolEqPf
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_4d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConcreteGramHermitianNondegenerateLatticeSelfDuaStatement
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WordFrameDualTupleGramIntegralityStatement
import Definitions.hex_01.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdaptedStatement
import Definitions.hex_c5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstantsStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImageStatement
import Definitions.hex_d4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImageStatement
import Definitions.hex_e0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoordsStatement
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRealPointsBijectiveMultiplicativeStatement
import Definitions.hex_d0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFundDomainVolumeClassical
import Theorems.hex_92.hex_65.Thm_GlobalTheory_CovDom_formallyUnramified_host
import Theorems.hex_4c.hex_22.Thm_GlobalTheory_CovDom_isDomN
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_a0.hex_04.Thm_GlobalTheory_IntPair_Moves_symm
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_1b.hex_11.Thm_GlobalTheory_T_bessel_transport_isometry_frame_adapted
import Theorems.hex_73.hex_e3.Thm_GlobalTheory_T_concrete_gram_hermitian_nondegenerate_lattice_selfDual
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_T_covolume_integral_unipotentRadical_real_points
import Theorems.hex_1d.hex_9a.Thm_GlobalTheory_T_fundamental_domain_normalising_constants
import Theorems.hex_b7.hex_ff.Thm_GlobalTheory_T_measurePi_pointsAtInfinitePlacesCMType_image
import Theorems.hex_ac.hex_f1.Thm_GlobalTheory_T_wordFrame_dualTuple_gram_integrality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open GlobalTheory GlobalTheory.CovDom
open Formalism.L2.SG.PoincareInHH.PoincareSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovDom
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (θ : ℝ) (C : Choice X θ) (u : D.what₂.Word), (Measure.pi (fun _ : D.what₂.Tau => haarLie (Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) 1) ((fun (x : X.B.I.Ginf) (τ : D.what₂.Tau) => (Matrix.of.symm (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) (x (vOf X τ))) : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)) '' Y.FN u)).toReal = (2 * D.host.v) ^ (((D.R.rS : ℝ) ^ 2 + (D.R.rS : ℝ) * D.R.k + (D.R.rS : ℝ) / 2) * Fintype.card D.what₂.Tau) := by
  intro D X Y θ C u
  obtain ⟨hs, hnum⟩ := GlobalTheory.T.fundamental_domain_normalising_constants D
  obtain ⟨hH, hSD⟩ := GlobalTheory.T.concrete_gram_hermitian_nondegenerate_lattice_selfDual D X
  obtain ⟨hF, hDu, hT⟩ := GlobalTheory.T.wordFrame_dualTuple_gram_integrality D X u
  obtain ⟨hM, hAd⟩ := GlobalTheory.T.bessel_transport_isometry_frame_adapted D X θ C u
  have hI := GlobalTheory.T.covolume_integral_unipotentRadical_real_points D.host.F D.host.E D.sp.cm.sig D.R.k D.R.rS (Jc X) (Lc X) (Pc X u) (fc X) (Tc u)
    (Ac X C) (sc D) (GlobalTheory.AdelicU.isCMExt_host D) (formallyUnramified_host D) hH hSD hF hDu hT hM hs hAd
  have h1 := hI.2 _ (isDomN D X Y θ C u)
  have hv : 0 ≤ 2 * D.host.v := by unfold Host.v Host.rdE; positivity
  change (Measure.pi _ (trX X C '' Y.FN u)).toReal = _
  rw [← GlobalTheory.T.measurePi_pointsAtInfinitePlacesCMType_image D, h1, hnum, ENNReal.toReal_ofReal (Real.rpow_nonneg hv _)]
end GlobalTheory.CovDom
