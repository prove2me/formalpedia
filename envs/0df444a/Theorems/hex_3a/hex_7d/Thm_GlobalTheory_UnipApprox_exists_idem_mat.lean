-- Prove2me | Theorems.hex_3a.hex_7d.Thm_GlobalTheory_UnipApprox_exists_idem_mat
-- name    : GlobalTheory.UnipApprox.exists_idem_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:15:41.300066+00:00
-- url     : https://prove2.me/theorems/3a7d2bd3-784d-550c-b5cd-5d42c7151e4f
-- title:
--   Unip Approx: exists idem mat
-- statement:
--   The Unip Approx construction uses the exists idem mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L327-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrongApproximationUnitaryUnipotentRadical.lean#L327-L345

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnipApprox.exists_idem_mat {E : Type} [Field E] [CharZero E] {s : E →+* E} {J K : Matrix n n E}
    (hs : ∀ a, s (s a) = a) (hJ : cT s J = J) (hJK : J * K = 1) (W : Submodule E (n → E))
    (hW : ∀ x ∈ W, ∀ y ∈ W, hform s J x y = 0) :
    ∃ e : Matrix n n E, e * e = e ∧ e * adj s J K e = 0 ∧ adj s J K e * e = 0 ∧ ∀ x, x ∈ W ↔ e *ᵥ x = x := by sorry
