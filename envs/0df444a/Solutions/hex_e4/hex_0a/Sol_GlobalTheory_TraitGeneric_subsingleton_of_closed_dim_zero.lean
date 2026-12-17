-- Prove2me | solution 1 for GlobalTheory.TraitGeneric.subsingleton_of_closed_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:49.992486+00:00
-- url     : https://prove2.me/submissions/ef28a786-0656-4caf-ac1d-7323137ce096

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimZeroStalkTrivialPeriod
import Theorems.hex_80.hex_7d.Thm_P2M_GlobalTheory_TraitGeneric_eq_of_specializes_of_dim_zero__3fe70e86e512
import Theorems.hex_54.hex_94.Thm_P2M_GlobalTheory_TraitGeneric_range_j_subset_abLocus__1e85197fc15e
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_cf.hex_c1.Thm_GlobalTheory_TorRef_closed_mem_abLocus_iff
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TraitGeneric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.TraitGeneric
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W],
    CDvr W → ∀ (χ : Sp W ⟶ Z.X) (tW : SAB H (Sp W)) (_ : SABMap tW Z.t χ) (PW : PELUnif (maximalIdeal W) tW),
    Set.range (jK W ≫ χ) ⊆ Set.range Z.j → ringKrullDim (Z.X.presheaf.stalk (χ (closedPoint W))) ≤ 0 →
    Subsingleton PW.D.toPre.X := by
  intro E _ _ _ H D l Xo c Z W _ _ _ hW χ tW m PW hr hd
  obtain ⟨h₁, h₂, h₃⟩ := hW
  let T : CDVR := { V := W }
  let g : Sp (FractionRing W) := ⟨⊥, Ideal.isPrime_bot⟩
  have hsp : jK W g ⤳ closedPoint W := by
    exact (PrimeSpectrum.le_iff_specializes (R := W) (jK W g) (closedPoint W)).1
      (IsLocalRing.le_maximalIdeal (jK W g).isPrime.ne_top)
  have hsp' : χ (jK W g) ⤳ χ (closedPoint W) := hsp.map χ.continuous
  have he : χ (jK W g) = χ (closedPoint W) := eq_of_specializes_of_dim_zero' _ _ hd hsp'
  have hab : χ (closedPoint W) ∈ abLocus Z.t.G := by
    rw [← he]
    exact range_j_subset_abLocus' Z (hr ⟨g, Scheme.Hom.comp_apply (jK W) χ g⟩)
  have hc : (closedPoint T.V : Sp T.V) ∈ abLocus tW.G :=
    (abLocus_pullback abLocusOne Z.t.semi m.cart.1 _).1 hab
  exact (closed_mem_abLocus_iff T PW).1 hc
end GlobalTheory.TraitGeneric
