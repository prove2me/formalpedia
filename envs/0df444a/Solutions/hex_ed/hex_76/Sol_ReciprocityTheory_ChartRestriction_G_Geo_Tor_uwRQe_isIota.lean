-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:18.296133+00:00
-- url     : https://prove2.me/submissions/4026f53e-4c5c-4d1d-a8a4-b3c345c553fb

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Theorems.hex_22.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {y : D.X} {g : Out.GtPtF D F} (h : g.IsIota y) : (uwRQe_ext D f hf g).IsIota y := by
  unfold Out.GtPtF.IsIota at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun χ => corr_of_val D.P.isLB fun p J hJ => ?_⟩
  · show uwRQe_rho f hf ≫ g.b = _
    rw [h1, uwRQe_cF D f hf y]
  · rw [uwRQe_val D f hf g χ _ p J hJ, val_corr hJ (h2 χ)]
    first
      | exact (val_pull _ _ _).trans ((congrArg (fun q => val (D.io y χ) q p J)
          (by rw [Category.assoc, uwRQe_rho_jFK f hf])).trans (val_pull _ _ _).symm)
      | exact (val_pull hJ _ _ _).trans ((congrArg (fun q => val (D.io y χ) q p J)
          (by rw [Category.assoc, uwRQe_rho_jFK f hf])).trans (val_pull hJ _ _ _).symm)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
