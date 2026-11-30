-- Prove2me | Theorems.hex_2f.hex_a2.Thm_GlobalTheory_Ex_Arch_FibPrim_differentiable_quot
-- name    : GlobalTheory.Ex.Arch.FibPrim.differentiable_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:57.831997+00:00
-- url     : https://prove2.me/theorems/2fa29bea-6151-5112-80f2-b0193168b201
-- title:
--   Fib Prim: differentiable quot
-- statement:
--   The Fib Prim construction uses the differentiable quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DifferentiableQuot.lean#L16-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DifferentiableQuot.lean#L16-L70

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_d6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DifferentiableQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch GlobalTheory.Ex.Arch.FibPrim
open GlobalTheory.CubeValues GlobalTheory.SymmetricSemicharacter GlobalTheory.FrameValue

theorem GlobalTheory.Ex.Arch.FibPrim.differentiable_quot {A : Over (Sp ℂ)} [GrpObj A] {X : Scheme.{0}} {L : LB X} {L' : LB A.left} (hL' : L'.IsLB)
    {φ : A.left ⟶ X} {w : LB.Iso L' (L.pull φ)} (hw : w.IsGen) {g : ℕ} (u : HolUnif A L' g)
    {J : (Sp ℂ ⟶ X) → L.ι} (hJ : ∀ ψ, ⊤ ≤ ψ ⁻¹ᵁ L.U (J ψ)) {fr : (Fin g → ℂ) → ℂ}
    (hfr : ∀ z i, ⊤ ≤ (u.ex z).left ⁻¹ᵁ L'.U i →
      fr z = valAt' (u.ex z).left _ (w.s (fun _ => J ((u.ex z).left ≫ φ), i)).val * u.fr i z)
    {K : Type} [Fintype K] {ψ : K → (X ⟶ X)} {ε : K → ℤ} {t : LB.Gen (LB.LinComb L ψ ε)} (ht : t.IsGen)
    {z : (Fin g → ℂ) → K → Fin g → ℂ} (hd : ∀ k, Differentiable ℂ fun v => z v k)
    (hz : ∀ v k, ((u.ex v).left ≫ φ) ≫ ψ k = (u.ex (z v k)).left ≫ φ) :
    Differentiable ℂ fun v => vF t ((u.ex v).left ≫ φ) J / ∏ k, fr (z v k) ^ ε k := by sorry
