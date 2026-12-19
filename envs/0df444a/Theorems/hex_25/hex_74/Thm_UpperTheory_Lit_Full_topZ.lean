-- Prove2me | Theorems.hex_25.hex_74.Thm_UpperTheory_Lit_Full_topZ
-- name    : UpperTheory.Lit.Full.topZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:31.099203+00:00
-- url     : https://prove2.me/theorems/25743832-430e-5426-a900-3ae8fd952081
-- title:
--   Full: top Z
-- statement:
--   The Full construction uses the top Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/SumOfOfFn.lean#L133-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/SumOfOfFn.lean#L133-L162

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_6e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompL
import Definitions.hex_d5.hex_e7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsCovByRelJacD
import Definitions.hex_98.hex_04.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
import Definitions.hex_0c.hex_d0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedTimesZ
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FSsEmb
import Definitions.hex_13.hex_5c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FZfirst
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_5f.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_SumOfOfFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open GlobalTheory.Parabolic (Embeds)
open GlobalTheory.ProdFlatten
attribute [local semireducible] EB

theorem UpperTheory.Lit.Full.topZ :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Δ : Segment k) (x z : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, z] a).1 = N), IsUnitarisable x.rep → IsUnitarisable z.rep → IsZSeg Δ z.rep → (prodIrr ![x, z] hd).IsIrreducible := by sorry
