-- Prove2me | Theorems.hex_3c.hex_66.Thm_GlobalTheory_GeoExists_exists_geoAll
-- name    : GlobalTheory.GeoExists.exists_geoAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:10:55.026574+00:00
-- url     : https://prove2.me/theorems/3c6608ea-3c42-5d62-9496-903f81a396ff
-- title:
--   Geo Exists: exists geo All
-- statement:
--   The Geo Exists construction uses the exists geo All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AllTrueFamilyDatum.lean#L161-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AllTrueFamilyDatum.lean#L161-L173

import Mathlib
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Framed
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_27.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllTrueFamilyGeometryStatement
import Definitions.hex_01.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineVectorBesselExistenceStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGeometricMeasureVolumeStatement
import Definitions.hex_ea.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsKFinOfMem
import Definitions.hex_40.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllTrueFamilyGeometryColumnStatement
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalComponentVectorRelationStatement
import Definitions.hex_e0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSymmetricDataAtTypePlacesStatement
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLevelData
import Definitions.hex_f7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalComponentPlacesCharacterizedStatement
import Definitions.hex_7d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalComponentAtSplitPlaceStatement
import Definitions.hex_73.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FixLevCompactOpen
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EasyInputs
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_dd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AllTrueFamilyDatum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoExists
set_option maxHeartbeats 2000000

theorem GlobalTheory.GeoExists.exists_geoAll : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.StrongApproxSU → ∀ {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ u : B.Word, ∃ a : GeoAll W u, a.Is ∧ a.True ∧ (∀ r s, (a.g.oT B.R.m rfl).iA r s = if r.val = s.val then 1 else 0) ∧ GlobalTheory.MiTop.Framed a.d.B := by sorry
