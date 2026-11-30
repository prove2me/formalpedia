-- Prove2me | Theorems.hex_26.hex_b0.Thm_GlobalTheory_TwistDet_exists_coord
-- name    : GlobalTheory.TwistDet.exists_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:46.088313+00:00
-- url     : https://prove2.me/theorems/26b01b8e-ffd9-5bbd-9cb7-38f3527920f6
-- title:
--   Twist Det: exists coord
-- statement:
--   The Twist Det construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L59-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L59-L78

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}

theorem GlobalTheory.TwistDet.exists_coord {Ball : Submodule (X.O i) (Y.Fm i j b)}
    (hA : Ball.map A ≤ Submodule.span (X.O i) (Set.range bs)) {ι : Type} [Fintype ι] (P : ι → PlE D.host)
    (Q : Finset (PlE D.host)) (M : ℕ)
    (hx : ∀ a, x • Y.thU i j b Q M (e a) ∈ LinearMap.range (Ball.subtype.rTensor _)) :
    ∃ m : Matrix (Fin n) (Fin n) (MvPolynomial ι (X.O i)), ∀ (k : ℕ) (u : ι → (X.Ok i k)ˣ)
      (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ), IsChi P Q u χ →
      Coord A bs e x Q M k χ (m.map (MvPolynomial.aeval fun q => (u q : X.Ok i k) - 1)) := by sorry
