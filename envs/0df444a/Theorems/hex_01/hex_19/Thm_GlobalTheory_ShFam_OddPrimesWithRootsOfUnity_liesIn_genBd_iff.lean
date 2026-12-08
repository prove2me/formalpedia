-- Prove2me | Theorems.hex_01.hex_19.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_liesIn_genBd_iff
-- name    : GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.liesIn_genBd_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:49:35.610173+00:00
-- url     : https://prove2.me/theorems/01196e8d-4e2d-5199-bd99-e8bdef914833
-- title:
--   Odd Primes With Roots Of Unity: lies In gen Bd iff
-- statement:
--   The Odd Primes With Roots Of Unity construction uses the lies In gen Bd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ToroidalBoundaryMetricData.lean#L306-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ToroidalBoundaryMetricData.lean#L306-L307

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable {σ σ' : c.F →+* ℂ}
variable [SmoothOfRelativeDimension Dw.dim (genStr Z)]
open GlobalTheory.ShFam.OddPrimesWithRootsOfUnity
variable (x : OddPrimesWithRootsOfUnity Z)

theorem GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.liesIn_genBd_iff (y : CxPts (genStr Z) σ) : LiesIn y (genBd Z) ↔ ∃ i, LiesIn y (x.cpt i) := by sorry
