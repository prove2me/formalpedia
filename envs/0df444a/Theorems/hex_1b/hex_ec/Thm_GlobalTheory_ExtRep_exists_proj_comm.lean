-- Prove2me | Theorems.hex_1b.hex_ec.Thm_GlobalTheory_ExtRep_exists_proj_comm
-- name    : GlobalTheory.ExtRep.exists_proj_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:45:01.415038+00:00
-- url     : https://prove2.me/theorems/1beceff5-f36f-5583-a3c1-90890bd25001
-- title:
--   Ext Rep: exists proj comm
-- statement:
--   The Ext Rep construction uses the exists proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtremalUnitVectorSameHighestImage.lean#L19-L26

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.ExtRep.exists_proj_comm (hσ : IsURepOn (UJset ε) σ) (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hU : IsKStableOn ε σ U) :
    ∃ E : H →L[ℂ] H, IsOrthProjOnto E U ∧ ∀ k ∈ Formalism.REAL.Kset ε, ∀ x, E (σ k x) = σ k (E x) := by sorry
