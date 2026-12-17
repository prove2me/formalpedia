-- Prove2me | Theorems.hex_25.hex_47.Thm_GlobalTheory_ChernPull_curvPoly_comp
-- name    : GlobalTheory.ChernPull.curvPoly_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:10:26.972606+00:00
-- url     : https://prove2.me/theorems/25477746-2ba0-5d89-9187-f30803d34394
-- title:
--   Chern Pull: curv Poly comp
-- statement:
--   The Chern Pull construction uses the curv Poly comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDet.lean#L99-L109

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_61.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMulStatement
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDet
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_ConvFE_jac
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.ChernPull
open ReciprocityTheory.L2DbarEstimates (V)
open ComplexConjugate
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.ChernPull.curvPoly_comp {H : V n → Matrix r r ℂ} {φ : V n → V n} {v : V n} (hφ : AnalyticAt ℂ φ v)
    (h2 : MContDiffAt 2 H (φ v)) (hu : IsUnit (H (φ v)).det) :
    curvPoly (fun x => H (φ x)) v = (curvPoly H (φ v)).map (substAlg (jac φ v)) := by sorry
