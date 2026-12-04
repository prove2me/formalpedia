-- Prove2me | Theorems.hex_32.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Ht_PointCurve_recR_map
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.recR_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:04:21.035737+00:00
-- url     : https://prove2.me/theorems/32a3fe23-93c8-5447-8b48-981d9d7444f8
-- title:
--   Point Curve: rec R map
-- statement:
--   The Point Curve construction uses the rec R map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L342-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NumberFieldPointHeight.lean#L342-L368

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_98.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScaling
import Definitions.hex_36.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightAssemblyFinal
import Definitions.hex_37.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
import Definitions.hex_51.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_PNefOnFibresRelabel
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_93.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointHeight
import Theorems.hex_57.hex_84.Thm_P2M_GroundTheory_Heights__Heights_isPrime_map_ringEquiv_iff_9444e6a7af2b
import Theorems.hex_bc.hex_78.Thm_P2M_GroundTheory_Heights__Heights_length_int_quotient_map_5647412ff0d4
import Theorems.hex_64.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_length_localizedModule_quotient_map_06587b043cc3
import Theorems.hex_96.hex_89.Thm_P2M_GroundTheory_Heights__Heights_map_ringEquiv_injective_a552ea8108be
import Theorems.hex_4d.hex_77.Thm_P2M_GroundTheory_Heights__Heights_minimalPrimes_map_ringEquiv_b33fb8696bed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.PointCurve
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar.Small
open GroundTheory.Heights₂.Heights (Coord blockIdx Cone BlockNonzero coordField coordVec flatCone projPts orbitIdeal
  map_ringEquiv_injective mem_map_ringEquiv_iff minimalPrimes_map_ringEquiv isPrime_map_ringEquiv_iff
  length_int_quotient_map length_localizedModule_quotient_map)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
variable [DecidableEq K] [Nonempty K]

theorem GlobalTheory.CompanionTheory.Ar.Ht.PointCurve.recR_map (e : ∀ k, ι k ≃ Fin (n k + 1)) {x : Cone n (AlgebraicClosure ℚ)} (hx : BlockNonzero x)
    {W : Ideal (MRing ι)} (hW : W.map (ren e) = orbitIdeal x) (A : GroundTheory.Heights₂.Heights.HermLine n)
    (C : HermLine ι) (s : MRing ι) (hs : IsSectionOn (orbitIdeal x) A.toGeo (ren e s))
    (harch : arInt (W.map (ren e)) (ren e s) A.toGeo (Fin.elim0 : Fin 0 → HermLine (blockIdx n)) =
      arInt W s C (Fin.elim0 : Fin 0 → HermLine ι))
    (I : Ideal (MRing ι) → (m : ℕ) → (Fin m → HermLine ι) → ℝ)
    (I' : Ideal (MRing (blockIdx n)) → (m : ℕ) → (Fin m → HermLine (blockIdx n)) → ℝ) :
    recR I' (orbitIdeal x) (Fin.elim0 : Fin 0 → HermLine (blockIdx n)) A.toGeo (ren e s) =
      recR I W (Fin.elim0 : Fin 0 → HermLine ι) C s := by sorry
