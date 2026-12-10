-- Prove2me | Theorems.hex_3d.hex_e8.Thm_GlobalTheory_GradedPieces_exists_diag
-- name    : GlobalTheory.GradedPieces.exists_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:44:32.432343+00:00
-- url     : https://prove2.me/theorems/3de8adf4-25c4-5ad5-afe6-d0cdb70ec861
-- title:
--   Graded Pieces: exists diag
-- statement:
--   The Graded Pieces construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GradedLineBundleExists.lean#L244-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GradedLineBundleExists.lean#L244-L285

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Theorems.hex_04.hex_4b.Thm_GlobalTheory_Frames_FramedBaseChange_tan_bc
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_PeriodNonempty_exists_diag
import Theorems.hex_63.hex_45.Thm_GlobalTheory_SS_ArcInf_TwoVarSetup_exists_diag
import Theorems.hex_d9.hex_76.Thm_GlobalTheory_TriangularIsometryBoundedPowers_exists_diag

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

theorem GlobalTheory.GradedPieces.exists_diag (hty : ∀ σ, Z.ty σ = Finset.range (Dw.mult σ + 1)) {U U' : Z.X.Opens} {hU : IsAffineOpen U}
    {hU' : IsAffineOpen U'} (hV : IsAffineOpen (U ⊓ U')) {w : Vecs Dw (Y Z.i).t Γ(Z.X, U)}
    {w' : Vecs Dw (Y Z.i).t Γ(Z.X, U')} (hw : IntFrame Z hU w) (hw' : IntFrame Z hU' w') (σ : E →+* ℂ) :
    ∃ D : Fin (Dw.mult σ) → Γ(Z.X, U ⊓ U'), ∀ (k : Type) [Field k] (φ : Γ(Z.X, U) →+* k) (φ' : Γ(Z.X, U') →+* k)
      (x : Sp k ⟶ Z.X) (hx : spMap φ ≫ hU.fromSpec = x) (hx' : spMap φ' ≫ hU'.fromSpec = x), Set.range x ⊆ Z.opn →
      Diag (fun i => tanOf (tan_bc hw' φ' hx' σ i)) (fun i => tanOf (tan_bc hw φ hx σ i))
        fun a => valR x (U ⊓ U') (D a) := by sorry
