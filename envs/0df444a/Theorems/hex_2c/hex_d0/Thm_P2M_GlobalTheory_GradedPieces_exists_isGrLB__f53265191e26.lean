-- Prove2me | Theorems.hex_2c.hex_d0.Thm_P2M_GlobalTheory_GradedPieces_exists_isGrLB__f53265191e26
-- name    : P2M_GlobalTheory_GradedPieces_exists_isGrLB__f53265191e26
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:01:53.862466+00:00
-- url     : https://prove2.me/theorems/2cd0a4a0-5a0d-5124-bbce-ac35b332fee2
-- title:
--   P2 M Global Theory Graded Pieces exists is Gr LB  f53265191e26: P2 M Global Theory Graded Pieces exists is Gr LB  f53265191e26
-- statement:
--   The P2 M Global Theory Graded Pieces exists is Gr LB  f53265191e26 construction uses the P2 M Global Theory Graded Pieces exists is Gr LB  f53265191e26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GradedLineBundleExists.lean#L332-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GradedLineBundleExists.lean#L332-L378

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.LocM GlobalTheory.Points
open GlobalTheory GlobalTheory.GradedPieces
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : Mdl Y i₀)
variable {Z}
variable (Z)

theorem P2M_GlobalTheory_GradedPieces_exists_isGrLB__f53265191e26 (hZ : HasDR Z) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) : ∃ L, IsGrLB Z e L := by sorry

alias «GlobalTheory».«GradedPieces».«exists_isGrLB'» := P2M_GlobalTheory_GradedPieces_exists_isGrLB__f53265191e26
