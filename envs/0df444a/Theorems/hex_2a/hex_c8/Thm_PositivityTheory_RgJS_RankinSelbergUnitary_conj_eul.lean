-- Prove2me | Theorems.hex_2a.hex_c8.Thm_PositivityTheory_RgJS_RankinSelbergUnitary_conj_eul
-- name    : PositivityTheory.RgJS.RankinSelbergUnitary.conj_eul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:32.217586+00:00
-- url     : https://prove2.me/theorems/2ac82f51-2652-535c-b28f-26d248087e8a
-- title:
--   Rankin Selberg Unitary: conj eul
-- statement:
--   The Rankin Selberg Unitary construction uses the conj eul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L18-L26

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary

theorem PositivityTheory.RgJS.RankinSelbergUnitary.conj_eul {W : Type} (q : W → ℕ) {A B : Type} [Fintype A] [Fintype B] (α : W → A → ℂ) (β : W → B → ℂ) (s : ℂ) :
    conj (eul q α β s) = eul q β α (conj s) := by sorry
