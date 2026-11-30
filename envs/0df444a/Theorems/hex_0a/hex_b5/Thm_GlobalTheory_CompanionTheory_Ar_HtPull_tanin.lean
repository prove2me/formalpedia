-- Prove2me | Theorems.hex_0a.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_HtPull_tanin
-- name    : GlobalTheory.CompanionTheory.Ar.HtPull.tanin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:04.370124+00:00
-- url     : https://prove2.me/theorems/0ab5fcbe-df52-5514-ba32-1f384cfc4ce2
-- title:
--   Ht Pull: tanin
-- statement:
--   The Ht Pull construction uses the tanin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualMapSnd.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualMapSnd.lean#L46-L58

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_9e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtPull

theorem GlobalTheory.CompanionTheory.Ar.HtPull.tanin : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] (q : X) (v : epsAt (X.fromSpecStalk q) ⟶ G), IsTanAt G _ v → ∀ W : G.left.Opens, (η[G]).left q ∈ W → ⊤ ≤ v.left ⁻¹ᵁ W := by sorry
