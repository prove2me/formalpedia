-- Prove2me | Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst
-- name    : GlobalTheory.DiscEval.IsEval.subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:54:12.465255+00:00
-- url     : https://prove2.me/theorems/36c91bbf-09fb-5e84-bfc0-9c593f9c35d0
-- title:
--   Is Eval: subst
-- statement:
--   The Is Eval construction uses the subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L193-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L193-L231

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.IsEval.subst (hp : IsUnit (p : B)) (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L)
    {u : PowerSeries A} (hu : constantCoeff u = 0) {x y : C} {M : ℕ} (hM : 0 < M) (hx : (p : C) ∣ x ^ M)
    (hy : ∀ n, (p : C) ^ (n / M) ∣ y - ∑ j ∈ range n, o (coeff j u) * x ^ j) {w : B}
    (hw : IsEval p i κ L (i y) w) : IsEval p i κ (L.subst (PowerSeries.map a u)) (i x) w := by sorry
