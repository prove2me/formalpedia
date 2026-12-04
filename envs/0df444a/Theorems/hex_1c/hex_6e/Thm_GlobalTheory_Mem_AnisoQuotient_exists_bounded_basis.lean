-- Prove2me | Theorems.hex_1c.hex_6e.Thm_GlobalTheory_Mem_AnisoQuotient_exists_bounded_basis
-- name    : GlobalTheory.Mem.AnisoQuotient.exists_bounded_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:13:09.613411+00:00
-- url     : https://prove2.me/theorems/1c6e79b0-bc3d-55e4-8bb8-2c9ccac179bf
-- title:
--   Aniso Quotient: exists bounded basis
-- statement:
--   The Aniso Quotient construction uses the exists bounded basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L165-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundedUnitary.lean#L165-L254

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}
variable {σ : E →+* E}

theorem GlobalTheory.Mem.AnisoQuotient.exists_bounded_basis [IsTotallyComplex E] (hτ : Function.Bijective fun i => InfinitePlace.mk (τ i))
    (hσ : ∀ i x, τ i (σ x) = star (τ i x)) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0)
    (han : ∀ x, x ≠ 0 → Formalism.UG.hform σ J x x ≠ 0) :
    ∃ R : ℝ, ∀ G : Matrix (Fin n) (Fin n) (I → ℂ),
      Formalism.UG.cT (starRingEnd (I → ℂ)) G * J.map (Pi.ringHom τ) * G = J.map (Pi.ringHom τ) →
      ∃ B : Matrix (Fin n) (Fin n) E, B.det ≠ 0 ∧ (∀ a b, IsIntegral ℤ (B a b)) ∧
        ∀ a b, ‖(G * B.map (Pi.ringHom τ)) a b‖ ≤ R := by sorry
