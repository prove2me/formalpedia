-- Prove2me | Theorems.hex_44.hex_f8.Thm_GlobalTheory_NormLevelCompare_hat_smul_mem
-- name    : GlobalTheory.NormLevelCompare.hat_smul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:14.579717+00:00
-- url     : https://prove2.me/theorems/44f89663-bdc6-5d84-b8fa-348b4ebf5d76
-- title:
--   Norm Level Compare: hat smul mem
-- statement:
--   The Norm Level Compare construction uses the hat smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L203-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L203-L212

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)

theorem GlobalTheory.NormLevelCompare.hat_smul_mem {V : Type} [AddCommGroup V] [Module ℚ V] (L : Set V)
    {z : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af} (hz : z ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat) {t : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af ⊗[ℚ] V}
    (ht : t ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L) : z • t ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L := by sorry
