-- Prove2me | Theorems.hex_09.hex_15.Thm_GlobalTheory_LocM_IntChart_vec_eq
-- name    : GlobalTheory.LocM.IntChart.vec_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:49:10.496789+00:00
-- url     : https://prove2.me/theorems/0915bedd-9b1c-5375-bc0a-d84babca47bd
-- title:
--   Int Chart: vec eq
-- statement:
--   The Int Chart construction uses the vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentVec.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentVec.lean#L76-L80

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVec
import Theorems.hex_04.hex_4b.Thm_GlobalTheory_Frames_FramedBaseChange_tan_bc
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.GradedPieces
open GlobalTheory.CechPic (cls)
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z : Mdl Y i₀}
open GlobalTheory.LocM.IntChart
variable (c c' c'' : IntChart Z)

theorem GlobalTheory.LocM.IntChart.vec_eq {R : Type} [CommRing R] (φ : Γ(Z.X, c.U) →+* R) {x : Sp R ⟶ Z.X} (hx : spMap φ ≫ c.aff.fromSpec = x)
    (h : ⊤ ≤ x ⁻¹ᵁ c.U) (σ : E →+* ℂ) (a : Fin (Dw.mult σ)) : c.vec x h σ a = tanOf (tan_bc c.int φ hx σ a) := by sorry
