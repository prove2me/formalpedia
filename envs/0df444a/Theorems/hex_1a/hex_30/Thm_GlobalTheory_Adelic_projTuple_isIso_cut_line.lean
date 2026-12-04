-- Prove2me | Theorems.hex_1a.hex_30.Thm_GlobalTheory_Adelic_projTuple_isIso_cut_line
-- name    : GlobalTheory.Adelic.projTuple.isIso_cut_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:07:55.597382+00:00
-- url     : https://prove2.me/theorems/1a30b820-7637-5801-9903-ad9f7ed878d7
-- title:
--   proj Tuple: is Iso cut line
-- statement:
--   The proj Tuple construction uses the is Iso cut line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L85-L107

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
open GlobalTheory.Adelic.projTuple

theorem GlobalTheory.Adelic.projTuple.isIso_cut_line : IsIso ((lineBC.cut fun _ : Fin 1 => ![1, 0]).subschemeι ≫ lineBC.str) := by sorry
