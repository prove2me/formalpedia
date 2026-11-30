-- Prove2me | Theorems.hex_1d.hex_a6.Thm_GlobalTheory_CompanionTheory_KTypeCone_lift_highest
-- name    : GlobalTheory.CompanionTheory.KTypeCone.lift_highest
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:46.949419+00:00
-- url     : https://prove2.me/theorems/1da6b9be-6c1b-56c3-a520-9e4e7709de73
-- title:
--   KType Cone: lift highest
-- statement:
--   The KType Cone construction uses the lift highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L53-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L53-L85

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem GlobalTheory.CompanionTheory.KTypeCone.lift_highest [AddCommGroup X] [Module ℂ X] {Kf : Fin n → Fin n → Module.End ℂ Y}
    (hK : ∀ a b (x y : Y), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) {S : Submodule ℂ Y} [FiniteDimensional ℂ S]
    (hS : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (π : Y →ₗ[ℂ] X) (KX : Fin n → Fin n → Module.End ℂ X)
    (hπ : ∀ a b y, π (Kf a b y) = KX a b (π y)) {ν : Fin n → ℝ} {m : Y} (hm : m ∈ S)
    (hx : KHighest (fun _ => true) KX ν (π m)) :
    ∃ y ∈ S, π y = π m ∧ KHighest (fun _ => true) Kf ν y := by sorry
