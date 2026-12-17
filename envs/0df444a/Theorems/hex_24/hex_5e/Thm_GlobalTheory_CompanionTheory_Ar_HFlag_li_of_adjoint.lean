-- Prove2me | Theorems.hex_24.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_HFlag_li_of_adjoint
-- name    : GlobalTheory.CompanionTheory.Ar.HFlag.li_of_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:24:34.027772+00:00
-- url     : https://prove2.me/theorems/245e367a-78a5-52c1-a4c4-6471063bbb45
-- title:
--   HFlag: li of adjoint
-- statement:
--   The HFlag construction uses the li of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompFieldExtension.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompFieldExtension.lean#L51-L58

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_44.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeVectorBundlePullbackStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_97.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_b7.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCptStatement
import Definitions.hex_64.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompFieldExtension
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HFlag
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']

theorem GlobalTheory.CompanionTheory.Ar.HFlag.li_of_adjoint {i : Ω →+* Ω'} (j : V →+ V') (jd : Module.Dual Ω V →+ Module.Dual Ω' V')
    (h : ∀ w v, jd w (j v) = i (w v)) {n : ℕ} {b : Fin n → Module.Dual Ω V} (hb : LinearIndependent Ω b) :
    LinearIndependent Ω' fun k => jd (b k) := by sorry
