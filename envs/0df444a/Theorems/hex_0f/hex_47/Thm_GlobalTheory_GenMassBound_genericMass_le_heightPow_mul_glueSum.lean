-- Prove2me | Theorems.hex_0f.hex_47.Thm_GlobalTheory_GenMassBound_genericMass_le_heightPow_mul_glueSum
-- name    : GlobalTheory.GenMassBound.genericMass_le_heightPow_mul_glueSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:57:15.287577+00:00
-- url     : https://prove2.me/theorems/0f47d848-99f0-5f5c-b738-84a1d400f2d0
-- title:
--   Gen Mass Bound: generic Mass le height Pow mul glue Sum
-- statement:
--   The Gen Mass Bound construction uses the generic Mass le height Pow mul glue Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericMassLeHeightPowMulGluedCount.lean#L109-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericMassLeHeightPowMulGluedCount.lean#L109-L239

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassPairingClassBounds
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOntoStatement
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClassesStatement
import Definitions.hex_54.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightedCountGluedLatticesEqMassMulLocalStatement
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCountStatement
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFramesStatement
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_a8.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalPairingClassStableUnitriangularChangeStatement
import Definitions.hex_63.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairValueInvariantUnitriangularChangeStatement
import Definitions.hex_83.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericMassLeHeightPowMulGluedCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt Formalism.L2.SG.NGData Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMassBound

theorem GlobalTheory.GenMassBound.genericMass_le_heightPow_mul_glueSum : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), 4 * D.R.rS + 7 ≤ D.R.k → ∀ {K : Type} (Fm : LocFam (zOf Y) K (NuC D)) (γ : PN.Pts D.host.E D.R.rS), 0 < Fm.V0 → (∃ (w : Point D.host.E (D.R.rS + 1)) (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (Y0 : ∀ p : PlF D, Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep), toPts w = γ ∧ (∃ n ∈ NRat (lf D (X.Fu u)), ∀ a, frame F a = n (frame (lf D (X.Fu u)) a)) ∧ ZhatOM (ZhatL F F') = ptMat w ∧ TotPos (Gval F F') ∧ BaseOK (Tu D u) (Tu D u') F F' Fm.P Fm.d0 ∧ MassLaw F F' Fm.P Fm.d0 Fm.V0 ∧ ∀ p ∈ Fm.P, Fm.ngenL p = (ngenLoc (Fm.R p) (Fm.d0 p) (clsLoc ((zOf Y).M p) (Y0 p))).toReal ∧ ∃ (d : LocNG.Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), LocNG.IsTermOver (Fm.FP p) d t ∧ (locH (zOf Y) p).Zhat t.f t.f' ∈ clsLoc ((zOf Y).M p) (Y0 p)) → 0 < Fm.toL.ngenTot ∧ (∀ p ∈ Fm.P, 1 ≤ (Fm.FP p).Hp) ∧ ∃ (w : Point D.host.E (D.R.rS + 1)) (G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), toPts w = γ ∧ G'.zt = G'.fl.z ∧ TotPos (Gval (lf D (X.Fu u)) G') ∧ IsInCell (ZhatOM (ZhatL (lf D (X.Fu u)) G')) w ∧ ∀ s : Finset (LV D), Glue (lf D (X.Fu u)) G' s → s.Nonempty ∧ Fm.toL.ngenTot ≤ Fm.toL.Htot ^ (3 * (D.R.rS + 1) ^ 2) * glueSum (lf D (X.Fu u)) G' s := by sorry
