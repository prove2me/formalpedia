-- Prove2me | solution 1 for GlobalTheory.T.p_adic_embedding_place_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:14:35.00259+00:00
-- url     : https://prove2.me/submissions/4fa1f893-723e-4366-984d-15c5536e3b8c

import Mathlib
import Definitions.hex_0b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtension
import Mathlib
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_02.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtensionStatement
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_82.hex_82.Thm_GlobalTheory_TrueGeo_ExtOfEmb_exists_ext
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ_[p]), ∃ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v), (p : 𝓞 F) ∈ v.asIdeal ∧ ∀ a, ‖ι a‖ ≤ 1 ↔ a ∈ e.O := by
  first | exact @GlobalTheory.TrueGeo.ExtOfEmb.exists_ext | exact GlobalTheory.TrueGeo.ExtOfEmb.exists_ext | (intros; apply GlobalTheory.TrueGeo.ExtOfEmb.exists_ext <;> assumption)
end _root_.GlobalTheory.T
