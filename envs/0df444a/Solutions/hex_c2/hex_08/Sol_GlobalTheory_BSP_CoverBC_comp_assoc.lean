-- Prove2me | solution 1 for GlobalTheory.BSP.CoverBC.comp_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:45:19.701523+00:00
-- url     : https://prove2.me/submissions/4ca260e8-ff9e-424f-84d4-66c1bc45eb06

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_5b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushout
import Theorems.hex_ee.hex_21.Thm_GlobalTheory_BSP_CoverBC_hom_ext
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_UnramIdem_hom_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.CoverBC
variable {l : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.BSP.CoverBC
theorem _root_.solution {P₁ P₂ P₃ P₄ : Obj l R} (c : Hom P₃ P₄) (b : Hom P₂ P₃) (a : Hom P₁ P₂) :
    (c.comp b).comp a = c.comp (b.comp a) := hom_ext rfl
end GlobalTheory.BSP.CoverBC
