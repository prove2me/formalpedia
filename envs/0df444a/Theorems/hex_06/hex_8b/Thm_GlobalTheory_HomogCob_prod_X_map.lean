-- Prove2me | Theorems.hex_06.hex_8b.Thm_GlobalTheory_HomogCob_prod_X_map
-- name    : GlobalTheory.HomogCob.prod_X_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:38:58.879524+00:00
-- url     : https://prove2.me/theorems/068bdddd-bca3-53c1-ae96-e3a45ee4ef41
-- title:
--   Homog Cob: prod X map
-- statement:
--   The Homog Cob construction uses the prod X map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L126-L132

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

theorem GlobalTheory.HomogCob.prod_X_map {σ τ : Type} (g : σ → τ) (δ : σ →₀ ℕ) :
    (δ.prod fun s n => (X (g s) : MvPowerSeries τ R) ^ n) = monomial (δ.mapDomain g) 1 := by sorry
