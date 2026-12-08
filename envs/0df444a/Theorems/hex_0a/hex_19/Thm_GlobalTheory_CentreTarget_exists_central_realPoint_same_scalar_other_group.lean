-- Prove2me | Theorems.hex_0a.hex_19.Thm_GlobalTheory_CentreTarget_exists_central_realPoint_same_scalar_other_group
-- name    : GlobalTheory.CentreTarget.exists_central_realPoint_same_scalar_other_group
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:08:55.474414+00:00
-- url     : https://prove2.me/theorems/0a193996-1374-52eb-b7c3-2b88957e2fb8
-- title:
--   Centre Target: exists central real Point same scalar other group
-- statement:
--   The Centre Target construction uses the exists central real Point same scalar other group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L195-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L195-L219

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CentreTarget
variable {D : D7}

theorem GlobalTheory.CentreTarget.exists_central_realPoint_same_scalar_other_group (A : HSp D) {S : HSp D} {y : DefSp S} (hy : y.Is) {b : GA D S} (hb : b ∈ GinfC S)
    (hc : b ∈ Subgroup.center (GA D S)) (i₀ : Fin S.rank) :
    ∃ a ∈ GinfC A, a ∈ Subgroup.center (GA D A) ∧ ∃ c c' : AE D, c * c' = 1 ∧ Formalism.L2.Theta.mt S b = c • 1 ∧ Formalism.L2.Theta.mt A a⁻¹ = c' • 1 := by sorry
