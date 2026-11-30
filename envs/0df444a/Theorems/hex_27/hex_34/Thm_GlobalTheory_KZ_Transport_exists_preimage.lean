-- Prove2me | Theorems.hex_27.hex_34.Thm_GlobalTheory_KZ_Transport_exists_preimage
-- name    : GlobalTheory.KZ.Transport.exists_preimage
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:44:27.665699+00:00
-- url     : https://prove2.me/theorems/27343b3c-4ac7-446c-8fd7-6bd946ba085f
-- title:
--   Transport: exists preimage
-- statement:
--   The Transport construction uses the exists preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleHeckePolyTransportRingEquiv.lean#L67-L86

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Transport
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.KZ.Transport.exists_preimage (ι : R ≃+* S) (N l : ℕ) (lam : Letter → R) {P : FreeAlgebra S Letter} (hP : P ∈ admissibleLettersSubalgebra S N l) :
    ∃ Q ∈ admissibleLettersSubalgebra R N l, ι (FreeAlgebra.lift R lam Q) = FreeAlgebra.lift S (fun T => ι (lam T)) P ∧
      ∀ F, mapF (ι : R →+* S) (FreeAlgebra.lift R (opL R N l) Q F) =
        FreeAlgebra.lift S (opL S N l) P (mapF (ι : R →+* S) F) := by sorry
