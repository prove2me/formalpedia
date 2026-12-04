-- Prove2me | Theorems.hex_3c.hex_e4.Thm_GlobalTheory_Adelic_HermSys_isHeight_iff_of_degree_eq
-- name    : GlobalTheory.Adelic.HermSys.isHeight_iff_of_degree_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:35.916678+00:00
-- url     : https://prove2.me/theorems/3ce49ad9-824d-5edc-bd1f-c56a08ed9247
-- title:
--   Herm Sys: is Height iff of degree eq
-- statement:
--   The Herm Sys construction uses the is Height iff of degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L202-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L202-L209

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)

theorem GlobalTheory.Adelic.HermSys.isHeight_iff_of_degree_eq {d : ℕ} {g : MvPolynomial (Fin (T.D + 1) × Fin T.N) F}
    (hg : IsChowForm T.imageIdeal T.D d g) (hd : (d : ℤ) = T.del) {h : ℝ} :
    T.IsHeight h ↔ ∃ f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F, IsChowForm T.imageIdeal T.D d f ∧
      ((T.D : ℝ) + 1) * T.del * h = formHeight d T.w T.A f := by sorry
