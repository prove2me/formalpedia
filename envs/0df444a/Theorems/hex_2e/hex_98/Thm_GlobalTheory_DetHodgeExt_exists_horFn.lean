-- Prove2me | Theorems.hex_2e.hex_98.Thm_GlobalTheory_DetHodgeExt_exists_horFn
-- name    : GlobalTheory.DetHodgeExt.exists_horFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:56:22.675043+00:00
-- url     : https://prove2.me/theorems/2e98aa88-7284-5515-91d9-d711e6c28302
-- title:
--   Det Hodge Ext: exists hor Fn
-- statement:
--   The Det Hodge Ext construction uses the exists hor Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L67-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothExtensionOfPhaseFunction.lean#L67-L97

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLnRatioMetLe
import Definitions.hex_8b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPreconnectedComplexPointsOpenVariety
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionEqHorizontalGenerator
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExtensionOfPhaseFunction
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.DetHodgeExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.DetHodgeExt.exists_horFn {Y : Model Xo c β} (T : TorModel Y) {σ : c.F →+* ℂ} (hσ : Formalism.L2.PjFree.GoodEmb c σ) {r : ℕ}
    {U : Formalism.L2.PjFree.Unf Xo c σ r} (hU : Formalism.L2.PjFree.IsUnf U) (hr : 1 ≤ Dw.p + Dw.q)
    (hl : ∀ p : ℕ, p.Prime → l.GoodAt p) {τ : E →+* ℂ} (hτ : τ (H.rt : E) = H.rt0) :
    ∃ h : CxFr T.Z σ → ℂ, HorFn τ h ∧ ∃ b : U.Comp → ℝ, ∀ k (y : (U.X k).dom), IsOrth (U.X k) y.1 →
      ‖h ⟨cxPt T.Z (U.un k y), cxFrame T.Z (U.un k y)⟩‖ ^ 2 = b k := by sorry
