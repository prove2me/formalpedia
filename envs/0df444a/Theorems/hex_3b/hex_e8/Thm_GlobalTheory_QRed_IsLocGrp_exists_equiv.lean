-- Prove2me | Theorems.hex_3b.hex_e8.Thm_GlobalTheory_QRed_IsLocGrp_exists_equiv
-- name    : GlobalTheory.QRed.IsLocGrp.exists_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:41:16.539476+00:00
-- url     : https://prove2.me/theorems/3be8b4c8-34a7-59d6-bc44-8d3864252e23
-- title:
--   Is Loc Grp: exists equiv
-- statement:
--   The Is Loc Grp construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PeriodGroupsReduceSplitPlaceFamilySucc.lean#L203-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PeriodGroupsReduceSplitPlaceFamilySucc.lean#L203-L233

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_04.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodGroupsReduceSplitPlaceFamilySucc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_CovolTransport_exists_equiv
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_Mem_InfGroup_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QRed
variable {D : D7}
variable {k Y : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype Y] [DecidableEq Y]
variable {V : HSp D} {w : Pl D} {gl : GL Y k →* GA D V}

theorem GlobalTheory.QRed.IsLocGrp.exists_equiv (h : IsLocGrp V w gl) {P P' : Pl D → Prop} (hP : ∀ v, P v ↔ w = v ∨ P' v) (hw : ¬ P' w) :
    ∃ e : (grpAt V P' × GL Y k) ≃ₜ* grpAt V P, ∀ x, (e x : GA D V) = x.1.1 * gl x.2 := by sorry
