-- Prove2me | Theorems.hex_3b.hex_9e.Thm_GlobalTheory_Adelic_ker_constantCoeff_eq_span
-- name    : GlobalTheory.Adelic.ker_constantCoeff_eq_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:10:27.122139+00:00
-- url     : https://prove2.me/theorems/3b9eb87a-0611-566e-acab-b5f30ccfba3d
-- title:
--   Adelic: ker constant Coeff eq span
-- statement:
--   The Adelic construction uses the ker constant Coeff eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerConstantCoeffEqSpan.lean#L46-L56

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

theorem GlobalTheory.Adelic.ker_constantCoeff_eq_span (σ R : Type) [CommRing R] :
    RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) = Ideal.span (Set.range X) := by sorry
