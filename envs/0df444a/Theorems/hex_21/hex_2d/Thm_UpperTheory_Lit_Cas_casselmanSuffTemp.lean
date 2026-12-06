-- Prove2me | Theorems.hex_21.hex_2d.Thm_UpperTheory_Lit_Cas_casselmanSuffTemp
-- name    : UpperTheory.Lit.Cas.casselmanSuffTemp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:13:55.47783+00:00
-- url     : https://prove2.me/theorems/212d7009-e264-535c-93ec-aaae0f77f382
-- title:
--   Cas: casselman Suff Temp
-- statement:
--   The Cas construction uses the casselman Suff Temp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnSuff.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnSuff.lean#L299-L303

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnSuff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel GlobalTheory.CompanionTheory.CoeffBound
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Cas.casselmanSuffTemp (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : CasselmanSuffTemp k := by sorry
