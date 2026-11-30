-- Prove2me | Theorems.hex_13.hex_a3.Thm_GlobalTheory_GoodPtsModel_smul_mem_supSet
-- name    : GlobalTheory.GoodPtsModel.smul_mem_supSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:39:47.771122+00:00
-- url     : https://prove2.me/theorems/13a3156b-4d67-5821-8e13-e27894af573b
-- title:
--   Good Pts Model: smul mem sup Set
-- statement:
--   The Good Pts Model construction uses the smul mem sup Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/BddGoodOfBddAll.lean#L82-L96

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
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
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}

theorem GlobalTheory.GoodPtsModel.smul_mem_supSet {W : Submodule c.F (Rul Xo c)} {a : c.F} (ha : 0 ≤ vLa la a) {f : Rul Xo c}
    (hf : f ∈ supSet Xo c la W) : a • f ∈ supSet Xo c la W := by sorry
