-- Prove2me | solution 1 for GlobalTheory.ShFam.AsmCheck.nonempty_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:15:12.334649+00:00
-- url     : https://prove2.me/submissions/7d4bcaa6-6a2e-46e7-a890-4a191c6d45b5

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_1d.hex_74.Thm_GlobalTheory_ShFam_AsmCheck_two_lt_half
import Theorems.hex_d3.hex_8e.Thm_GlobalTheory_OrbitScalar_exists_mem_dom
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
namespace GlobalTheory.ShFam.AsmCheck
theorem _root_.solution {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) : Nonempty (KeySec s.Xo κ.c) :=
  GlobalTheory.T.exists_key_section_unif _ _ _ _ _ _ _ _ (s.U κ.σ₀) κ.good_σ₀ s.isUnf
    (fun _ => GlobalTheory.OrbitScalar.exists_mem_dom _) (s.unf _ κ.good_σ₀).2.2.1 s.geo S.two_le (two_lt_half D)
end GlobalTheory.ShFam.AsmCheck
