-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDualCrystal.cupSquare_crys_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T05:44:16.123887+00:00
-- url     : https://prove2.me/submissions/e7744439-eb5d-432e-b074-040f1ac4cdb5

import Mathlib
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_da.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupAlgebraisation
import Definitions.hex_29.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfRelativeDimensionSpreadFromGeneric
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpHomAlgebraisationOfReductions
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRing
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_Published_AbelianDualCrystal_cupSquare_crys
import Theorems.hex_c1.hex_83.Thm_GlobalTheory_AbDual_exists_prod_pullback
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_AbDual_grpMor_prod
import Theorems.hex_43.hex_3f.Thm_GlobalTheory_AbDual_isPullback_prod
import Theorems.hex_4a.hex_78.Thm_GlobalTheory_AbDual_smooth_prod
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_70.hex_99.Thm_GlobalTheory_SS_StrictLaw_isPullback_prod
import Theorems.hex_fe.hex_1b.Thm_GlobalTheory_TorusUnit_isPullback_prod
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.CrysConn
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AbelianDualCrystal
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}
  {A B A' B' : Over (Sp R)} [GrpObj A] [GrpObj B] [GrpObj A'] [GrpObj B'] {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀]
  [GrpObj B₀] {i : A₀.left ⟶ A.left} {j : B₀.left ⟶ B.left} {i' : A₀.left ⟶ A'.left} {j' : B₀.left ⟶ B'.left}
  {g g' : ℕ}
namespace GlobalTheory.Published.AbelianDualCrystal
theorem _root_.solution (H : AbelianDeRham.Free) (H' : CrystallineDeRham) (hκ : IsNilDP κ)
    (hπ : Function.Surjective π) (hI : RingHom.ker π = I) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (hB : IsAbelianScheme B) (hg' : SmoothOfRelativeDimension g' B.hom)
    (h : IsGrpPullback A₀ A (spMap π) i) (k : IsGrpPullback B₀ B (spMap π) j) :
    CupSquare κ (spMap π) (A₀ ⊗ B₀) := by
  obtain ⟨l, l₁, l₂⟩ := exists_prod_pullback h k
  exact cupSquare_crys H H' hκ hπ hI (ReciprocityTheory.ChartRestriction.G.Geo.Tor.AbelianSchemeGerms.isAbelianScheme_tensor A B hA hB)
    (smooth_prod hg hg') (isPullback_prod h.1 k.1 l₁ l₂) (grpMor_prod (liftMor κ h) (liftMor κ k) l₁ l₂)
end GlobalTheory.Published.AbelianDualCrystal
