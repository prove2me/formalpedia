-- Prove2me | Theorems.hex_23.hex_65.Thm_GlobalTheory_Adelic_LinSys_ncard_subPts_of_isIso
-- name    : GlobalTheory.Adelic.LinSys.ncard_subPts_of_isIso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:19.469983+00:00
-- url     : https://prove2.me/theorems/23659b5d-bb62-54bc-9016-fd91aecda455
-- title:
--   Lin Sys: ncard sub Pts of is Iso
-- statement:
--   The Lin Sys construction uses the ncard sub Pts of is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L38-L44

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

theorem GlobalTheory.Adelic.LinSys.ncard_subPts_of_isIso {k : Type} [Field k] (S : LinSys k) (I : S.Y.IdealSheafData)
    [IsIso (I.subschemeι ≫ S.str)] (Ω : Type) [Field Ω] [Algebra k Ω] : (S.subPts I Ω).ncard = 1 := by sorry
