-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.exists_isFreeGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:21.431653+00:00
-- url     : https://prove2.me/submissions/f80ceca4-1652-4272-ac40-cdbfdb70c82e

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_c5.hex_88.Thm_GlobalTheory_TopForm_isFreeGen_dForm
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_exists_basis_kaehler_uniformiser
import Theorems.hex_e3.hex_99.Thm_GlobalTheory_trdeg_eq_of_basis_kaehler
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) :
    ∃ ω : Forms E.const n, IsFreeGen E.ring ω := by
  letI := E.const.toAlgebra
  letI := c.toAlgebra
  haveI : IsScalarTower k E.ring K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.EssFiniteType k E.ring := E.essFiniteType
  haveI := formallySmooth_of_isRegularLocalRing_of_perfectField k E.ring
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible E.ring
  obtain ⟨m, z, b, -, hb⟩ := exists_basis_kaehler_uniformiser k ht
  have h1 := trdeg_eq_of_basis_kaehler k K b
  have h2 := IsTranscendenceBasis.cardinalMk_eq_trdeg (R := k) hx
  rw [h1, Cardinal.mk_fin] at h2
  obtain rfl : n = m + 1 := by exact_mod_cast h2
  exact ⟨_, isFreeGen_dForm z b hb⟩
end GlobalTheory.FieldPair.Place
