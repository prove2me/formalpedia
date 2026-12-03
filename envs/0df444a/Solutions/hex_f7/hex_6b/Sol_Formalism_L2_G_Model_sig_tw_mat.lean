-- Prove2me | solution 1 for Formalism.L2.G.Model.sig_tw_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:59.801154+00:00
-- url     : https://prove2.me/submissions/e0492daa-2e00-4b95-b7a6-ebde7c190d37

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Theorems.hex_22.hex_3d.Thm_Formalism_L2_G_Model_sig_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
variable [Fact p.Prime]
namespace Formalism.L2.G.Model
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ) {k : ℕ}
    (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℕ) (hs : s < n') :
    letI : Algebra (WF p n') O := algOfIdent j φ
    (kapR h).mapMatrix (sigMat p n' O g (s : ℤ)) = la_tw ι σ s (matQ φ g) := by
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact sig_tw h φ hφ g s hs a b
end Formalism.L2.G.Model
