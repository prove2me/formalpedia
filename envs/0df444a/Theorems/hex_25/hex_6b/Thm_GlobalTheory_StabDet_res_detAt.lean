-- Prove2me | Theorems.hex_25.hex_6b.Thm_GlobalTheory_StabDet_res_detAt
-- name    : GlobalTheory.StabDet.res_detAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:39:13.63832+00:00
-- url     : https://prove2.me/theorems/256b85ba-5f60-574d-a827-d0163ea02cc4
-- title:
--   Stab Det: res det At
-- statement:
--   The Stab Det construction uses the res det At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralUnitDeterminantAtIdempotentResidue.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralUnitDeterminantAtIdempotentResidue.lean#L47-L56

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralUnitDeterminantAtIdempotentResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabDet

theorem GlobalTheory.StabDet.res_detAt {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {g : GA D V} (hg : finE V g ∈ St β)
    (e : AE D) (he : e * e = e) (PP : Pl D.host.E) (hP : Formalism.L2.NTheta.IsIdemAt e PP) :
    ((Matrix.GeneralLinearGroup.det (redFn β PP (finE V g)) : (kP PP)ˣ) : kP PP) =
      resS D.host.F PP ⟨toEAf D ((GlobalTheory.VecInv.detAt e he V g : (AE D)ˣ) : AE D), toEAf_detAt_mem hg e he⟩ := by sorry
