-- Prove2me | Theorems.hex_1b.hex_64.Thm_GlobalTheory_CentreTarget_weilOperator_equal_scalars_acts_by_scalar_fock
-- name    : GlobalTheory.CentreTarget.weilOperator_equal_scalars_acts_by_scalar_fock
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:08:22.496683+00:00
-- url     : https://prove2.me/theorems/1b64a1b6-f269-5cb3-9687-aab06c4e3467
-- title:
--   Centre Target: weil Operator equal scalars acts by scalar fock
-- statement:
--   The Centre Target construction uses the weil Operator equal scalars acts by scalar fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L227-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RealCentreActsByCharacterOnIsotypicSlices.lean#L227-L255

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

theorem GlobalTheory.CentreTarget.weilOperator_equal_scalars_acts_by_scalar_fock {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hθ : IsInfFam θ) {A S : HSp D} {x : DefSp A} {y : DefSp S}
    (hx : x.Is) (hy : y.Is) {k : KerDat A S} (hk : k.Is ψ θ x y) {a : GA D A} {b : GA D S} {c c' : AE D}
    (hcc : c * c' = 1) (hb : Formalism.L2.Theta.mt S b = c • 1) (ha : Formalism.L2.Theta.mt A a⁻¹ = c' • 1) :
    ∃ l : ℂ, ∀ P, k.om (a, b) (pureTensorO ψ θ A S x.s y.s x.B y.B k.vac P) =
      l • pureTensorO ψ θ A S x.s y.s x.B y.B k.vac P := by sorry
