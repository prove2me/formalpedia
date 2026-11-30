-- Prove2me | Theorems.hex_2b.hex_1c.Thm_PositivityTheory_Xgn_A_powspan_mul_mem_gen
-- name    : PositivityTheory.Xgn.A_powspan.mul_mem_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:53:55.107119+00:00
-- url     : https://prove2.me/theorems/2b1c6703-02d1-496b-9d84-d1d1f508e79e
-- title:
--   A powspan: mul mem gen
-- statement:
--   The A powspan construction uses the mul mem gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPowspan.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPowspan.lean#L9-L11

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_6c.hex_64.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPowspan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_powspan
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.Xgn.A_powspan.mul_mem_gen (R : Subalgebra o Ω) (S : Set Ω) {a e : Ω} (ha : a ∈ R) (he : e ∈ S) :
    a * e ∈ spanOver R S := by sorry
