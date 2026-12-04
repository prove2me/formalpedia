-- Prove2me | Theorems.hex_09.hex_e4.Thm_GlobalTheory_HolChartLift_exists_frames_of_holPeriods
-- name    : GlobalTheory.HolChartLift.exists_frames_of_holPeriods
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:05:08.789388+00:00
-- url     : https://prove2.me/theorems/09e4660f-54fe-5beb-bee8-5306cfeb3cba
-- title:
--   Hol Chart Lift: exists frames of hol Periods
-- statement:
--   The Hol Chart Lift construction uses the exists frames of hol Periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFramesOfHolPeriods.lean#L168-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFramesOfHolPeriods.lean#L168-L280

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_00.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_IsStrictDom
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolChartLift
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
open GlobalTheory.TorsionHolomorphic
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℂ W]
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Frames GlobalTheory.FrameUnif

theorem GlobalTheory.HolChartLift.exists_frames_of_holPeriods {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} (c : Coeff l)
    (σ : c.F →+* ℂ) {g : ℕ} (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (D : Datum H) (X : Data E r)
    (φ : D.La ≃ₗ[𝓞 E] X.Λ) (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hp : D.p = Dw.p) (hq : D.q = Dw.q)
    (hr : r = Dw.p + Dw.q) (hp0 : X.p0 = Dw.q) (hty : ∀ τ : E →+* ℂ, τ ∈ X.Ψ ↔ τ (H.rt : E) = H.rt0)
    (hef : ∀ a b, ((D.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b)))
    (hneg : r ≠ 0 → ∀ τ ∈ X.Ψ, (τ X.ξ0).im < 0) {m : ℕ} {B : Set (Fin m → ℂ)} (hB : IsOpen B)
    (P : (Fin m → ℂ) → (D.La →+ (Fin g → ℂ)))
    (hP : IsHolPeriods D (fun j => Formalism.L2.PjFree.relab c σ (e j).1) B P) {b₀ : Fin m → ℂ} (hb₀ : b₀ ∈ B) :
    ∃ (B₁ : Set (Fin m → ℂ)) (x' : (Fin m → ℂ) → Frame X.Ψ r), IsOpen B₁ ∧ b₀ ∈ B₁ ∧ B₁ ⊆ B ∧
      DifferentiableOn ℂ x' B₁ ∧ ∀ b ∈ B₁, ∃ x ∈ X.dom, (∀ a j, P b a j =
        Formalism.L2.PjFree.perFr X x (φ a : Fin r → E) (Formalism.L2.PjFree.relab c σ (e j).1) (e j).2) ∧
        ∃ β ∈ Bor X.Ψ r, x' b = rmul x β := by sorry
