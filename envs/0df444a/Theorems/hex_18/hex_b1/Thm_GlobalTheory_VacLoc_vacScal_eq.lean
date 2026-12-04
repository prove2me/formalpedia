-- Prove2me | Theorems.hex_18.hex_b1.Thm_GlobalTheory_VacLoc_vacScal_eq
-- name    : GlobalTheory.VacLoc.vacScal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:44:13.765329+00:00
-- url     : https://prove2.me/theorems/18b1b21e-bda8-5e4c-90b4-8d4aacbd9dca
-- title:
--   Vac Loc: vac Scal eq
-- statement:
--   The Vac Loc construction uses the vac Scal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilVacuumEqResidueCharDetSmul.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilVacuumEqResidueCharDetSmul.lean#L198-L206

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserActionStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}

theorem GlobalTheory.VacLoc.vacScal_eq {S T : HSp D} {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)}
    {P : Finset (Pl D.host.E)} {cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {g : GA D S} {h : GA D T}
    {χS χT : (AE D)ˣ →* Circle} {x y : (AE D)ˣ}
    (hx : ((χT x : Circle) : ℂ) =
      ∏ PP ∈ P, ((cT PP (Matrix.GeneralLinearGroup.det (redFn βS PP (finE S g))) : ℂˣ) : ℂ))
    (hy : ((χS y : Circle) : ℂ) =
      ∏ PP ∈ P, ((cS PP (Matrix.GeneralLinearGroup.det (redFn βT PP (finE T h))) : ℂˣ) : ℂ)) :
    vacScal βS βT P cS cT g h = (splitFacO χS χT x y : ℂ) := by sorry
