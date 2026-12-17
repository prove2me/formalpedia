-- Prove2me | solution 1 for GlobalTheory.ShFam.KitEx.kits_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:54.595124+00:00
-- url     : https://prove2.me/submissions/ac209e22-7dc3-4515-91b5-c967764404ec

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_86.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicPackageStatement
import Definitions.hex_6a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnifStatement
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Theorems.hex_62.hex_b9.Thm_GlobalTheory_ShFam_KitEx_flag_nonempty
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_ShFam_KitEx_key_nonempty
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_43.Thm_GlobalTheory_T_exists_padic_package
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
theorem _root_.solution : ∀ D : D7, ∃ ng : NgPkg, ∀ (A : Amb D) (F : SrcFam A) (L : CmList A) (C : CxSt D.what₂.LL)
    (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)), Nonempty (Kits F L C jC ng) := by
  intro D
  obtain ⟨ng, hng⟩ := GlobalTheory.T.exists_padic_package D
  refine ⟨ng, fun A F L C jC => ⟨fun N j hN hj κ => ?_⟩⟩
  exact kitOf _ L C (flag_nonempty _).some (key_nonempty _).some (hng N j _ jC hj).some
end GlobalTheory.ShFam.KitEx
