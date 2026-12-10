-- Prove2me | Theorems.hex_09.hex_f4.Thm_GlobalTheory_SecJet_Orders_jetVal_eq
-- name    : GlobalTheory.SecJet.Orders.jetVal_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:20:41.720222+00:00
-- url     : https://prove2.me/theorems/09f4b4d5-6a08-564b-8b05-917c47f216d0
-- title:
--   Orders: jet Val eq
-- statement:
--   The Orders construction uses the jet Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L361-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFiltrationSectionCombination.lean#L361-L372

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.SecJet.Orders.jetVal_eq {y : epsR R ⟶ G} (hy : IsTangent y) {U : G.left.Opens} (he : ⊤ ≤ orig G ⁻¹ᵁ U) (k : ℕ)
    (u z : Γ(G.left, U)) (hz : vh (orig G) U he z = 0) :
    jetVal y k U (u * z ^ k) = vh (orig G) U he u *
      (vh (A := DualNumber R) y.left U (top_le_tangent hy he) z).snd ^ k * k.factorial := by sorry
