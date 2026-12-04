-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.reesCoefFam_cechH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:33.675651+00:00
-- url     : https://prove2.me/submissions/8072c314-0718-47c3-b5d7-bed9d65239a1

import Mathlib
import Definitions.hex_b2.hex_17.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegreeCech
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
import Theorems.hex_71.hex_69.Thm_GroundTheory_Arith_SchemeCoh_CechFamily_cechH_congr
import Theorems.hex_03.hex_21.Thm_GroundTheory_Arith_SchemeCoh_CechFamily_comp_cechH
import Theorems.hex_6a.hex_ce.Thm_GroundTheory_Arith_SchemeCoh_CechFamily_ofHom_cechH
import Theorems.hex_70.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_inter
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPow__reesDeg_11a749397820


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)
  {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
set_option maxHeartbeats 2000000
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) (x : cechH (reesPre I F) 𝔘 p) :
    (reesCoefFam I hF 𝔘 hU n).cechH p x =
      cechHMap 𝔘 (modulesAbMap (idealPowι I F n)).hom p ((reesDegFam I hF 𝔘 hU n).cechH p x) := by
  rw [← CechFamily.ofHom_cechH, ← CechFamily.comp_cechH]
  refine CechFamily.cechH_congr (fun t y => ?_) p x
  exact (idealPowι_reesDeg I hF (isAffineOpen_inter 𝔘 hU t) n y).symm
end GroundTheory.Arith.SchemeCoh
