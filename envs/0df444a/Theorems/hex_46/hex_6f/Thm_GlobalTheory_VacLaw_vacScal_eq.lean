-- Prove2me | Theorems.hex_46.hex_6f.Thm_GlobalTheory_VacLaw_vacScal_eq
-- name    : GlobalTheory.VacLaw.vacScal_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:50:23.660487+00:00
-- url     : https://prove2.me/theorems/466f7940-f42e-564a-8791-83f493a4eae6
-- title:
--   Vac Law: vac Scal eq
-- statement:
--   The Vac Law construction uses the vac Scal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionVacuumEqResidueDetCharOfFrameStabilize.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionVacuumEqResidueDetCharOfFrameStabilize.lean#L83-L87

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliserStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmulStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionVacuumEqResidueDetCharOfFrameStabilize
import Theorems.hex_18.hex_b1.Thm_GlobalTheory_VacLoc_vacScal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacLaw
variable {D : D7}

theorem GlobalTheory.VacLaw.vacScal_eq {S T : HSp D} (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D))
    (P : Finset (Pl D.host.E)) (cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (g : GA D S) (h : GA D T) :
    vacScal βS βT P cS cT g h =
      ((detScal S βS P (fun PP => (cT PP)⁻¹) g : ℂˣ) : ℂ) * ((detScal T βT P cS h : ℂˣ) : ℂ) := by sorry
