-- Prove2me | solution 2 for GlobalTheory.T.not_mem_div_uniformizer_pow_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:43:11.533425+00:00
-- url     : https://prove2.me/submissions/2756f528-af12-4a01-b02d-70cd7b0b54a0

import Mathlib
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemDivUniformizerPow
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_1e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemDivUniformizerPowStatement
import Theorems.hex_da.hex_d5.Thm_GlobalTheory_not_mem_div_uniformizer_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (V : ValuationSubring Ω), IsAbove R K V.toSubring → ∀ π : R, Irreducible π → ∀ x : Ω, x ≠ 0 → ∃ n : ℕ, x / algebraMap K Ω (algebraMap R K π) ^ n ∉ V := by
  first
  | exact GlobalTheory.not_mem_div_uniformizer_pow
  | (intros; exact GlobalTheory.not_mem_div_uniformizer_pow)
  | (apply GlobalTheory.not_mem_div_uniformizer_pow <;> first | assumption | infer_instance)
