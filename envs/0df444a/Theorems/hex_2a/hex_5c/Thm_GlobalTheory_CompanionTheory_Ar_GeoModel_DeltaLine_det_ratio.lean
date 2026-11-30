-- Prove2me | Theorems.hex_2a.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_det_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine.det_ratio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:49:17.751291+00:00
-- url     : https://prove2.me/theorems/2a5c6073-6745-5bf8-a3c4-b62bf47e3b2e
-- title:
--   Delta Line: det ratio
-- statement:
--   The Delta Line construction uses the det ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFramesAwayPrime.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFramesAwayPrime.lean#L104-L121

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_3c.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFramesAwayPrime
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoModel GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine
open GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine.det_ratio {L M : Lat ξ E} {r : ℕ} {b b₂ c c₂ : Fin r → E} {q : Cpt ξ} {T T₂ : Matrix (Fin r) (Fin r) Ω}
    (hb : L.IsFrameAt b q) (hb₂ : L.IsFrameAt b₂ q) (hc : M.IsFrameAt c q) (hc₂ : M.IsFrameAt c₂ q)
    (hT : ∀ k, c k = ∑ k', T k' k • b k') (hT₂ : ∀ k, c₂ k = ∑ k', T₂ k' k • b₂ k') :
    ∃ u, unitAt ξ q u ∧ T₂.det = u * T.det := by sorry
