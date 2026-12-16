-- Prove2me | solution 1 for GlobalTheory.ShFam.KitEx.key_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:10.134523+00:00
-- url     : https://prove2.me/submissions/e5cf2760-1f3d-4594-a308-c87530916ca3

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_86.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicPackageStatement
import Definitions.hex_6a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnifStatement
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_d3.hex_8e.Thm_GlobalTheory_OrbitScalar_exists_mem_dom
import Theorems.hex_2d.hex_e1.Thm_GlobalTheory_ShFam_CmDim_cm_dim
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_7f.hex_52.Thm_GlobalTheory_T_exists_key_section_unif
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitEx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
namespace GlobalTheory.ShFam.KitEx
theorem _root_.solution (s : FinalTheorems S κ) : Nonempty (KeySec s.Xo κ.c) :=
  GlobalTheory.T.exists_key_section_unif _ _ _ _ _ _ _ _ (s.U κ.σ₀) κ.good_σ₀ s.isUnf
    (fun _ => GlobalTheory.OrbitScalar.exists_mem_dom _) (s.unf _ κ.good_σ₀).2.2.1 s.geo S.two_le (CmDim.cm_dim D A).2.1
end GlobalTheory.ShFam.KitEx
