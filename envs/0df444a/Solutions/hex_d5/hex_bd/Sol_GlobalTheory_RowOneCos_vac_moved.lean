-- Prove2me | solution 1 for GlobalTheory.RowOneCos.vac_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:21.489897+00:00
-- url     : https://prove2.me/submissions/3738fa9e-2c87-4e79-85de-9b491ea8c39e

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InBigFb
import Definitions.hex_d1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowLatticesGoodPositionLargeDepthStatement
import Definitions.hex_f1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaDifferByTwistValuesLargeDepthStatement
import Definitions.hex_13.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunctionFockVectorDownwardArrow
import Definitions.hex_26.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleTensorComponentIdempotentSumAddConjEqOne
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepFockVectorSphericalOffS
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CarriesLatticeCompletionOfTrivialAtPlaces
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_28.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlacesIffPlaceSetProd
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovesLocalSuppIff
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelStepVectorEqHeisenbergCombinationVacuum
import Definitions.hex_03.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLattice
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_34.hex_42.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NonemptyOffDatOfTrueD
import Definitions.hex_de.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleCosetOffTwistPlacesLargeDepth
import Theorems.hex_ec.hex_74.Thm_GlobalTheory_RowOneCos_moves_of_le
import Theorems.hex_f4.hex_ba.Thm_GlobalTheory_RowOneCos_sd_row
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_e3.hex_42.Thm_GlobalTheory_Core_Mi_FrameMove_hat_iff_of_moves
import Theorems.hex_26.hex_e2.Thm_GlobalTheory_Core_Mi_FrameMove_mulVec_mem_ideal
import Theorems.hex_9b.hex_4d.Thm_GlobalTheory_DownFock_isThetaFunO_fock_down
import Theorems.hex_f8.hex_bd.Thm_GlobalTheory_FinPl_Model_tame
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_FinPl_TamePlaces_tame
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_FockHol_CoeffDiff_fock
import Theorems.hex_ec.hex_54.Thm_GlobalTheory_FockSph_isLatVac_pureTensorO_off
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_37.hex_fb.Thm_GlobalTheory_T_latticeVacuum_iff_placewise
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowOneCos
open GlobalTheory.FinPl (Lat idAt idOff grpAt grpOff latV InK Moves Vac InBig Tame UnrAt SplitCore)
open GlobalTheory.Core.Mi.FrameMove (mulVec_mem_ideal hat_iff_of_moves)
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
variable {G}
namespace GlobalTheory.RowOneCos
theorem _root_.solution (W : G.Weil) (ρ : RealMatch W) (t : T) (j : ℕ) (hj : j < D.R.m) {e : AE D} (he : IsIdemSum e (locPl G t))
    (Sf : Finset (GlobalTheory.FinPl.Pl D)) (hS : ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) ∈ Sf) (tame : ∀ v, Tame D v)
    {φ f : WO (G.V (.grid D.R.m j)) (G.V (.grid D.R.m (j + 1))) → ℂ}
    (hf : IsLocVec W (.mu t D.R.m j) e (ρ.vT D.R.m j) φ f) (Q) {N : Lat (G.V (.grid D.R.m j))}
    {N' : Lat (G.V (.grid D.R.m (j + 1)))} (hN : IsSelfDualC _ N) (hN' : IsSelfDualC _ N') {b b'}
    (hb : Moves _ b (G.Λ (.grid D.R.m j)) N fun _ => True) (hb' : Moves _ b' (G.Λ (.grid D.R.m (j + 1))) N' fun _ => True) :
    Vac W.ψ _ _ N N' (· ∉ Sf) (W.om (.mu t D.R.m j) (b, b') (W.fock (.mu t D.R.m j) f Q)) := by
  have hth := fun Q => GlobalTheory.DownFock.isThetaFunO_fock_down ρ t D.R.m j le_rfl hj he hf Q
  have h0 : Vac W.ψ _ _ (G.Λ (.grid D.R.m j)) (G.Λ (.grid D.R.m (j + 1))) (· ∉ Sf) (W.fock (.mu t D.R.m j) f Q) :=
    ⟨hth Q, GlobalTheory.FockSph.isLatVac_pureTensorO_off W.θ_is _ _ (ρ.vT_is t D.R.m j le_rfl hj) he hf.2 Sf hS hth Q⟩
  exact (GlobalTheory.T.latticeVacuum_iff_placewise D W.ψ _ _ _ _ _ (W.om_is (.mu t D.R.m j) ⟨le_rfl, hj⟩) _ _ (sd_row G j hj.le) (sd_row G (j + 1) hj)
    (· ∉ Sf) (fun v _ => tame v) _).2.2 h0 b b' N N' hN hN' (moves_of_le (fun _ _ => trivial) hb)
    (moves_of_le (fun _ _ => trivial) hb')
end GlobalTheory.RowOneCos
