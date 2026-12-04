-- Prove2me | Theorems.hex_07.hex_e8.Thm_GlobalTheory_HomogCob_mdr_inl
-- name    : GlobalTheory.HomogCob.mdr_inl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:05:20.126257+00:00
-- url     : https://prove2.me/theorems/07e81704-2563-52c8-b4f5-1843d875bb00
-- title:
--   Homog Cob: mdr inl
-- statement:
--   The Homog Cob construction uses the mdr inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L168-L170

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.mdr_inl {d : ℕ} (β : Fin d →₀ ℕ) (k : Fin d) :
    (β.mapDomain Sum.inr : Fin d ⊕ Fin d →₀ ℕ) (Sum.inl k) = 0 := by sorry
