-- Prove2me | Theorems.hex_1e.hex_f5.Thm_GlobalTheory_CuspRep_ContAut_continuous_map_pInf
-- name    : GlobalTheory.CuspRep.ContAut.continuous_map_pInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:59.388388+00:00
-- url     : https://prove2.me/theorems/1ef54000-ba16-5f14-a8a8-dd088ad07c52
-- title:
--   Cont Aut: continuous map p Inf
-- statement:
--   The Cont Aut construction uses the continuous map p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L25-L27

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ContAut
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)

theorem GlobalTheory.CuspRep.ContAut.continuous_map_pInf :
    Continuous (GeneralLinearGroup.map (pInf E) : GA E a → GL (Fin a) (Cinf E)) := by sorry
