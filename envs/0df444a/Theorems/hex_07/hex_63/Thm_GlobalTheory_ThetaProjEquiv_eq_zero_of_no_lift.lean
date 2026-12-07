-- Prove2me | Theorems.hex_07.hex_63.Thm_GlobalTheory_ThetaProjEquiv_eq_zero_of_no_lift
-- name    : GlobalTheory.ThetaProjEquiv.eq_zero_of_no_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:33.271003+00:00
-- url     : https://prove2.me/theorems/0763376d-2d64-517e-84f8-73ba1b99313c
-- title:
--   Theta Proj Equiv: eq zero of no lift
-- statement:
--   The Theta Proj Equiv construction uses the eq zero of no lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftLowestKTypeCompatibility.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftLowestKTypeCompatibility.lean#L24-L37

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvalInjective
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_79.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FundamentalDomainSetIntegralMulRight
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelCharStatement
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftLowestKTypeCompatibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaProjEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.ThetaProjEquiv.eq_zero_of_no_lift (R : RealDat D A Ks) (hW : R.models_HW) (hg : R.models_gW) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ)
    (g : G) (hn : ¬ ∃ κ, IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) κ) (x : (R.HW i σ).H) : x = 0 := by sorry
