-- Prove2me | Theorems.hex_33.hex_81.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_stabClassFinite_of
-- name    : PI.UnitaryGroupMassFormula.InHHClassFin.stabClassFinite_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T06:07:15.614304+00:00
-- url     : https://prove2.me/theorems/338155b2-1405-5ec6-b7f0-486c3b5067f4
-- title:
--   In HHClass Fin: stab Class Finite of
-- statement:
--   The In HHClass Fin construction uses the stab Class Finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/Development.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/Development.lean#L50-L74

import Definitions.hex_c3.hex_8f.Def_Formalism_PeriodIntegrals_InHHClassFin
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_3c.hex_12.Thm_Formalism_UG_Final_SigConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.UG PI.InHHClassFin
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin

theorem PI.UnitaryGroupMassFormula.InHHClassFin.stabClassFinite_of (hMono : ClassSetMono) (hIdx : ClassSetFinIdx) (hMap : ClassSetMap)
    (hTop : KgNhd) (hSig : SigConj)
    (hR : ∀ (I : Formalism.MainNotions.S.AutInst) (S : Set (Fin I.n → I.E)), DefiniteCompl I S → Restrict I S) :
    StabClassFinite := by sorry
