-- Prove2me | Theorems.hex_45.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Giv_coeff_graphLift_i2comp
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.coeff_graphLift_i2comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:02.889753+00:00
-- url     : https://prove2.me/theorems/4553bae2-64f7-47b2-959b-eb12ac02aa6f
-- title:
--   Giv: coeff graph Lift i2comp
-- statement:
--   The Giv construction uses the coeff graph Lift i2comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealArithmeticVarietyImage.lean#L197-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GraphIdealArithmeticVarietyImage.lean#L197-L243

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.coeff_graphLift_i2comp {g : (Σ k, ι₂ k) → MRing ι} {δ : K₂ → K → ℕ}
    (hg : ∀ q, IsMultiHomog (g q) (δ q.1)) (c : K ⊕ K₂ → ℕ) (F : MRing (Sum.elim ι ι₂))
    (b : K₂ →₀ ℕ) :
    coeff b (graphLift g (i2comp c F)) =
      if b = expDeg c then i2comp (baseDeg δ c) (coeff b (graphLift g F)) else 0 := by sorry
