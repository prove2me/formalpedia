-- Prove2me | Theorems.hex_16.hex_43.Thm_GlobalTheory_ChainOnto_SplitTransfer_seg_map_inv
-- name    : GlobalTheory.ChainOnto.SplitTransfer.seg_map_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:52:35.869559+00:00
-- url     : https://prove2.me/theorems/1643bf52-e4d6-5062-bc50-7ed070182318
-- title:
--   Split Transfer: seg map inv
-- statement:
--   The Split Transfer construction uses the seg map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SphericalParameterTransferSplitPlace.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SphericalParameterTransferSplitPlace.lean#L26-L51

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryChartsAllFinitePlacesFrameLatticeStatement
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_a0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumHeckeIdentitySplitPlaceChartsStatement
import Definitions.hex_9a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeOperatorMoveAcrossInvariantBilinearStatement
import Definitions.hex_90.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeEsymmScaledMultisetAddSegmentStatement
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralGLCommensuratedDoubleCosetCardInvSymmStatement
import Definitions.hex_83.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterTransferSplitPlace
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.SplitTransfer

theorem GlobalTheory.ChainOnto.SplitTransfer.seg_map_inv {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (x : ℂˣ) (t : ℕ) :
    (GlobalTheory.LFun.seg w x t).map (·⁻¹) = GlobalTheory.LFun.seg w x⁻¹ t := by sorry
