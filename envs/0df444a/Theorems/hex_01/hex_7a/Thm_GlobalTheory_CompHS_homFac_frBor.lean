-- Prove2me | Theorems.hex_01.hex_7a.Thm_GlobalTheory_CompHS_homFac_frBor
-- name    : GlobalTheory.CompHS.homFac_frBor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:40.461025+00:00
-- url     : https://prove2.me/theorems/017a0f55-8bc3-5df3-b97a-75673615b61c
-- title:
--   Comp HS: hom Fac fr Bor
-- statement:
--   The Comp HS construction uses the hom Fac fr Bor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/VolMeasureOfAdd.lean#L288-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/VolMeasureOfAdd.lean#L288-L315

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Theorems.hex_b0.hex_1e.Thm_Formalism_REAL_diagChar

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MeasureTheory Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ENNReal
open GlobalTheory
open GlobalTheory.CompHS
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt (exOf wtOf lieFacZ modelWt homN)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
variable {U}

theorem GlobalTheory.CompHS.homFac_frBor (hσ : GoodEmb c σ) (hU : IsUnf U) (la : AllWt.Weight Dw) {k k' : U.Comp} {w : (U.X k).dom}
    {w' : (U.X k').dom} {t : Ix Dw → (CAt σ)ˣ} (ht : FrBor t (U.un k w) (U.un k' w')) :
    homFac U x la k' w' * ‖diagChar (exOf Dw la 0) t‖ = homFac U x la k w := by sorry
