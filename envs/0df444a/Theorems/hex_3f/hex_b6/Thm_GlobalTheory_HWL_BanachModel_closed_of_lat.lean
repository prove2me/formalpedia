-- Prove2me | Theorems.hex_3f.hex_b6.Thm_GlobalTheory_HWL_BanachModel_closed_of_lat
-- name    : GlobalTheory.HWL.BanachModel.closed_of_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:08:27.125029+00:00
-- url     : https://prove2.me/theorems/3fb6a1d8-2bb6-5e8d-8e74-cc05f3d88781
-- title:
--   Banach Model: closed of lat
-- statement:
--   The Banach Model construction uses the closed of lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L143-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBanachModelTensorAcris.lean#L143-L157

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffTensorAcrisWithFrobeniusGaloisStatement
import Definitions.hex_95.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBanachModelTensorAcris
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.BanachModel
variable {p : ℕ} {A N : Type} [CommRing A] [NormedCommRing N] [Algebra A N]

theorem GlobalTheory.HWL.BanachModel.closed_of_lat (hp : 2 ≤ p)
    (hn : ∀ (x : N) (r : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ r ↔ ∃ y : A, x = (p : N) ^ r * algebraMap A N y)
    {B : Type} [CommRing B] (F : N →+* B) (S : Set B) (Λ : ℕ → AddSubgroup B)
    (h1 : ∀ n, ∀ b ∈ S, b ∈ Λ n) (h2 : ∀ b, (∀ n, b ∈ Λ n) → b ∈ S)
    (h3 : ∀ n, ∀ b ∈ Λ 0, (p : B) ^ n * b ∈ Λ n) (C : ℕ)
    (hC : ∀ y : A, (p : B) ^ C * F (algebraMap A N y) ∈ Λ 0) : IsClosed {x : N | F x ∈ S} := by sorry
