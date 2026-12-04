-- Prove2me | Theorems.hex_05.hex_87.Thm_GlobalTheory_HomogCob_subB
-- name    : GlobalTheory.HomogCob.subB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:47.912484+00:00
-- url     : https://prove2.me/theorems/0587cb58-1ee4-5dd1-89f6-d8e6600c4376
-- title:
--   Homog Cob: sub B
-- statement:
--   The Homog Cob construction uses the sub B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L233-L240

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

theorem GlobalTheory.HomogCob.subB {d : ℕ} (β : Fin d →₀ ℕ) (j i : Fin d) :
    (β.mapDomain Sum.inl : Fin d ⊕ Fin d →₀ ℕ) + Finsupp.single (Sum.inr i) 1 -
      Finsupp.single (Sum.inl j) 1 =
      (β - Finsupp.single j 1).mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1 := by sorry
