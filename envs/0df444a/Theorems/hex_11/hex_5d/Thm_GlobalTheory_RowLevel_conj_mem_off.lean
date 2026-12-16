-- Prove2me | Theorems.hex_11.hex_5d.Thm_GlobalTheory_RowLevel_conj_mem_off
-- name    : GlobalTheory.RowLevel.conj_mem_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:13:03.181593+00:00
-- url     : https://prove2.me/theorems/115da91b-e588-5f11-87e1-c02c8fad7c06
-- title:
--   Row Level: conj mem off
-- statement:
--   The Row Level construction uses the conj mem off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticFamilyLevelIdentity.lean#L52-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticFamilyLevelIdentity.lean#L52-L73

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_fd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevOfMem
import Definitions.hex_c9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftLaws
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_33.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFixedLevelElementEqProdLocalParts
import Definitions.hex_9e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateCompactMemLevel
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeReductionEqOneOfLocalComponentOne
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSuppVecLocEq
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_ba.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevel
import Definitions.hex_5a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointHeckeComponentTameAndResidual
import Definitions.hex_d2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedDepthOneLevelCharacterClosedForm
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdLocalParts
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticFamilyLevelIdentity
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
open GlobalTheory GlobalTheory.RowLevel

theorem GlobalTheory.RowLevel.conj_mem_off {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ N : GlobalTheory.FinPl.Lat V} {M : ℕ}
    (hβ : IsSDFrame V β Λ M) (hN : IsSelfDualC V N) (L : LevDat D.host.E ℂ V.rank) {P : GlobalTheory.FinPl.Pl D → Prop}
    (hP : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → ¬ P (PP.under (𝓞 D.host.F))) {b κ : GA D V} (hb : b ∈ GfC V)
    (hmv : ∀ p, P p → GlobalTheory.FinPl.Moves V b Λ N (· = p)) (hκ : GlobalTheory.FinPl.InK V N P κ) :
    b⁻¹ * κ * b ∈ levS V β L ∧ levChi V β L (b⁻¹ * κ * b) = 1 := by sorry
