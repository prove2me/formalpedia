-- Prove2me | Theorems.hex_17.hex_02.Thm_GlobalTheory_HomogCob_hom_mul
-- name    : GlobalTheory.HomogCob.hom_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:17.554161+00:00
-- url     : https://prove2.me/theorems/1702c94c-ba03-55ce-bf2c-4d9729c7d12b
-- title:
--   Homog Cob: hom mul
-- statement:
--   The Homog Cob construction uses the hom mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L14-L27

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

theorem GlobalTheory.HomogCob.hom_mul {σ : Type} {m n : ℕ} {g h : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≠ m → coeff e g = 0)
    (hh : ∀ e : σ →₀ ℕ, e.degree ≠ n → coeff e h = 0) :
    ∀ e : σ →₀ ℕ, e.degree ≠ m + n → coeff e (g * h) = 0 := by sorry
