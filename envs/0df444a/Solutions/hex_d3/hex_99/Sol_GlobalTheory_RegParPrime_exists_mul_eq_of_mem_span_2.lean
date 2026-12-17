-- Prove2me | solution 2 for GlobalTheory.RegParPrime.exists_mul_eq_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:19:18.529209+00:00
-- url     : https://prove2.me/submissions/f6055162-357a-4c48-8a49-f06e05216eca

import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackProportionalOfProporti
import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
import Definitions.hex_58.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequencePrimeDivisors
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.LogPair
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegParPrime
open ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (R : Type) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R p] {b x : A}
    (h : algebraMap A R x ∈ Ideal.span {algebraMap A R b}) : ∃ t ∉ p, ∃ s, t * x = s * b := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
  have h2 : algebraMap A R ((t : A) * x) = algebraMap A R (s * b) := by
    rw [map_mul, map_mul, ← hr, ← mul_assoc, IsLocalization.mk'_spec']
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl R).mp h2
  refine ⟨(c : A) * t, ?_, (c : A) * s, ?_⟩
  · exact fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim c.2 t.2
  · simpa [mul_assoc] using hc
