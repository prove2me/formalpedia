-- Prove2me | Theorems.hex_3d.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_scal_conj
-- name    : GlobalTheory.LevNorm.PlaceSys.gU_scal_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:17:37.875025+00:00
-- url     : https://prove2.me/theorems/3dc76d36-9d6b-43f7-a145-7a0eee23ae7f
-- title:
--   Place Sys: g U scal conj
-- statement:
--   The Place Sys construction uses the g U scal conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L76-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryScalarMulIntegralLocalToGlobal.lean#L76-L107

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r) {σ : A →+* A}

theorem GlobalTheory.LevNorm.PlaceSys.gU_scal_conj {Q Q' : P} {s : Z.K Q →+* Z.K Q'} (hs : ∀ a, s (Z.p Q a) = Z.p Q' (σ a))
    (hsO : ∀ x ∈ Z.O Q, s x ∈ Z.O Q') {n : ℕ} (G : GL (Fin n) S) (m : GL (Fin n) A)
    (hm : m ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) (c : (Z.K Q)ˣ)
    (x : GL (Fin n) (Z.O Q))
    (hc : (Z.p Q).mapMatrix (m : Matrix (Fin n) (Fin n) A) =
      (c : Z.K Q) • ((bc (Z.O Q).subtype x : GL (Fin n) (Z.K Q)) : Matrix (Fin n) (Fin n) (Z.K Q))) :
    ∃ y : GL (Fin n) (Z.O Q'), (Z.p Q').mapMatrix (m : Matrix (Fin n) (Fin n) A) =
      (s c)⁻¹ • ((bc (Z.O Q').subtype y : GL (Fin n) (Z.K Q')) : Matrix (Fin n) (Fin n) (Z.K Q')) := by sorry
