-- Prove2me | Theorems.hex_15.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__apply_of_eigen_86e5baf5e9b1
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__apply_of_eigen_86e5baf5e9b1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:15.10443+00:00
-- url     : https://prove2.me/theorems/156ec825-938c-522c-b422-1fe2d3c818e9
-- title:
--   P2 M Global Theory Companion Theory Ar Sandwich eval  apply of eigen 86e5baf5e9b1: P2 M Global Theory Companion Theory Ar Sandwich eval  apply of eigen 86e5baf5e9b1
-- statement:
--   The P2 M Global Theory Companion Theory Ar Sandwich eval  apply of eigen 86e5baf5e9b1 construction uses the P2 M Global Theory Companion Theory Ar Sandwich eval  apply of eigen 86e5baf5e9b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLabelBasesExist.lean#L93-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagLabelBasesExist.lean#L93-L104

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open Polynomial
variable {E : Type} [Field E] [NumberField E] {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__apply_of_eigen_86e5baf5e9b1 (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω) (w : 𝓞 E) {v : V}
    (hv : ρ w v = σ w • v) (p : (𝓞 E)[X]) : eval₂ (scal V σ) (ρ w) p v = σ (eval w p) • v := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Sandwich».«eval₂_apply_of_eigen» := P2M_GlobalTheory_CompanionTheory_Ar_Sandwich_eval__apply_of_eigen_86e5baf5e9b1
