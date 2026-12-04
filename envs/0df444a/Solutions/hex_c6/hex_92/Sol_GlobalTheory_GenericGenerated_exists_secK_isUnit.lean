-- Prove2me | solution 1 for GlobalTheory.GenericGenerated.exists_secK_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:16.846318+00:00
-- url     : https://prove2.me/submissions/f3a673c9-8318-48cc-8491-e25843ec2887

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Theorems.hex_ec.hex_c6.Thm_GlobalTheory_GenericGenerated_exists_sec_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.GenericGenerated
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.GenericGenerated
theorem _root_.solution : AmpleSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (k : ℕ), 4 ≤ k → ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G.hom (jK R)) (z : Z) (J), Geo.Tor.Good U.LG.L z J → ∃ s : U.SecK k, IsUnit (Geo.Tor.sval s r z J) := by
  intro hA R _ _ I D A G _ _ U k hk Z r z J hJ
  obtain ⟨N, s, hcov⟩ := (hA _ A k hk).1 ⊤ (isAffineOpen_top _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : pullback G.hom (jK R) ⟶ (A.A.hom ⁻¹ᵁ ⊤).toScheme,
      ρ ≫ (A.A.hom ⁻¹ᵁ ⊤).ι = U.gen.hom.left :=
    ⟨IsOpenImmersion.lift _ U.gen.hom.left (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      trivial), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show ρ (r z) ∈ ⨆ i, nonzeroLocus (s i) by rw [hcov]; trivial)
  exact exists_sec_isUnit A.isLB U.LG.isLB U.gen.hom.left U.gen.inv.left
    (congrArg (fun q => q.left) U.gen.inv_hom_id) (congrArg (fun q => q.left) U.gen.hom_inv_id) _ U.ext _ ρ hρ k
    (s i) r z hi J hJ
end GlobalTheory.GenericGenerated
