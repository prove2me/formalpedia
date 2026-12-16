-- Prove2me | solution 2 for GlobalTheory.TorRef.associated_pow_of_map
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:46:11.000014+00:00
-- url     : https://prove2.me/submissions/e68fed41-a0f3-4ace-8640-c65337dfcf19

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_84.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivityStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFormsRegularInConeStatement
import Definitions.hex_a5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPointStatement
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriodStatement
import Definitions.hex_ae.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularGermRepresentativeStatement
import Definitions.hex_b2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
theorem _root_.solution {W W' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CommRing W']
    [IsDomain W'] [IsDiscreteValuationRing W'] (ι : W →+* W') {ϖ : W} (hϖ : Irreducible ϖ) (hι : Irreducible (ι ϖ))
    {x : W} {n : ℕ} (h : Associated (ι x) (ι ϖ ^ n)) : Associated x (ϖ ^ n) := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact pow_ne_zero n hι.ne_zero (h.eq_zero_iff.mp rfl)
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hϖ
  have h2 : Associated ((ι ϖ) ^ k) ((ι ϖ) ^ n) := by
    have := hk.map ι
    rw [map_pow] at this
    exact this.symm.trans h
  have hkn : k = n := le_antisymm ((pow_dvd_pow_iff hι.ne_zero hι.not_isUnit).mp h2.dvd)
    ((pow_dvd_pow_iff hι.ne_zero hι.not_isUnit).mp h2.symm.dvd)
  rw [← hkn]; exact hk
