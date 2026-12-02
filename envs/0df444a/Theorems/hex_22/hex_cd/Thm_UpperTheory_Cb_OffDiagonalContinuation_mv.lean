-- Prove2me | Theorems.hex_22.hex_cd.Thm_UpperTheory_Cb_OffDiagonalContinuation_mv
-- name    : UpperTheory.Cb.OffDiagonalContinuation.mv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:24.682458+00:00
-- url     : https://prove2.me/theorems/22cde136-b18b-5fae-bf6a-a8d5375b6568
-- title:
--   Off Diagonal Continuation: mv
-- statement:
--   The Off Diagonal Continuation construction uses the mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L263-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/OffDiagonalContinuationInductive.lean#L263-L287

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_b5.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPfFive
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_11.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtalePurityFreeCover
import Definitions.hex_e9.hex_59.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_OffDiagonalContinuationInductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity
open UpperTheory UpperTheory.Cb UpperTheory.Cb.OffDiagonalContinuation
universe u
attribute [instance] Sys.g Sys.l
variable {J : Type} [SmallCategory J]

theorem UpperTheory.Cb.OffDiagonalContinuation.mv (q : ℕ) (i : ℤ) : ∃ d : ∀ {X : Scheme.{0}} {U V W P : X.Opens}, Sq U V W P → ∀ n : ℤ,
    Ht q (sch.obj P) n i →+ Ht q (sch.obj W) (n + 1) i,
    (∀ {X : Scheme.{0}} {U V W P : X.Opens} (c : Sq U V W P) (n : ℤ),
      Function.Exact (rDiff q i n c) (d c n) ∧ Function.Exact (d c n) (rPair q i (n + 1) c) ∧
      Function.Exact (rPair q i n c) (rDiff q i n c)) ∧
    ∀ {X' X : Scheme.{0}} (f : X' ⟶ X) {U' V' W' P' : X'.Opens} {U V W P : X.Opens} (c' : Sq U' V' W' P')
      (c : Sq U V W P) (hU : U' ≤ f ⁻¹ᵁ U) (hV : V' ≤ f ⁻¹ᵁ V) (hW : W' ≤ f ⁻¹ᵁ W) (hP : P' ≤ f ⁻¹ᵁ P) (n : ℤ)
      (x : Ht q (sch.obj P) n i),
      pull _ (sch.map (f.resLE W W' hW)) (tw q i) (n + 1) (d c n x) =
        d c' n (pull _ (sch.map (f.resLE P P' hP)) (tw q i) n x) := by sorry
