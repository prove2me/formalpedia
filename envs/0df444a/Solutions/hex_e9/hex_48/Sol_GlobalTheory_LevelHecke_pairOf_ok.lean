-- Prove2me | solution 1 for GlobalTheory.LevelHecke.pairOf_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:20:41.595307+00:00
-- url     : https://prove2.me/submissions/abbddd07-3e81-4850-bd1c-fa664a1b0059

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_fd.hex_57.Thm_GlobalTheory_LevelHecke_loc_sat
import Theorems.hex_dc.hex_58.Thm_GlobalTheory_LevelHecke_locExt_off
import Theorems.hex_50.hex_b8.Thm_GlobalTheory_LevelHecke_locExt_coe
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_LevelHecke_locExt_add
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_LevelHecke_locExt_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
namespace GlobalTheory.LevelHecke
theorem _root_.solution (res : R →+* k) (M : Submodule R V) (pr : M →+ W) (φ : Module.Dual k W)
    (hs : ∀ (a : R) z, pr (a • z) = res a • pr z) (hsurj : Function.Surjective pr) (hφ : φ ≠ 0) :
    (pairOf res M pr φ).Ok res := by
  refine ⟨loc_sat res M, fun x hx y hy => ?_, fun a x hx => ?_, fun x hx => ?_, ?_⟩
  · show φ _ = φ _ + φ _
    rw [locExt_add res M pr hs x hx y hy, map_add]
  · show φ _ = _ * φ _
    rw [locExt_smul res M pr hs a x hx, map_smul, smul_eq_mul]
  · show φ _ = 0
    rw [locExt_off res M pr x hx, map_zero]
  · by_contra h
    push Not at h
    apply hφ
    ext w
    obtain ⟨z, rfl⟩ := hsurj w
    have := h z
    change φ _ = 0 at this
    rwa [locExt_coe res M pr hs] at this
end GlobalTheory.LevelHecke
