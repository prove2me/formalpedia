-- Prove2me | Theorems.hex_1c.hex_eb.Thm_GlobalTheory_PhiGam_SenAdd_sh_one_le
-- name    : GlobalTheory.PhiGam.SenAdd.sh_one_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:02.809229+00:00
-- url     : https://prove2.me/theorems/1ceb7b79-8f52-462b-997b-72fc8c2b4b76
-- title:
--   Sen Add: sh one le
-- statement:
--   The Sen Add construction uses the sh one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GmultTransport.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GmultTransport.lean#L91-L93

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenAdd
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
omit [Module k V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PhiGam.SenAdd.sh_one_le (N : Submodule k⟦X⟧ V) : sh 1 N ≤ N := by sorry
