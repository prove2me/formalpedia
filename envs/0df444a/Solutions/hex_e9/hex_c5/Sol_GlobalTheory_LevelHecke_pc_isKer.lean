-- Prove2me | solution 1 for GlobalTheory.LevelHecke.pc_isKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:07.719315+00:00
-- url     : https://prove2.me/submissions/dd7ef66f-0d38-439f-a134-e24b213918dd

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelHecke_mem_loc
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_LevelHecke_locExt_spec
import Theorems.hex_f9.hex_2e.Thm_GlobalTheory_LevelHecke_cls_le_dual
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
variable {D : D7} {u : D.what₂.Word} {A : AtTTied u} {i : ℕ} {hi : i ≤ D.R.m}
namespace GlobalTheory.LevelHecke
theorem _root_.solution (P : LvTied u A i hi) (K : ClsTied u i hi) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    (pc P v c).IsKer (loc (A.res v) (Lk A i hi v c)) := by
  have hle : Lk A i hi v c ≤ Ld D u i hi c := sup_le (cls_le_dual K c) Submodule.smul_le_right
  intro y
  constructor
  · intro hy
    obtain ⟨s, hs, h⟩ := (mem_loc _ _ _).1 hy
    have hy' : y ∈ loc (A.res v) (Ld D u i hi c) := (mem_loc _ _ _).2 ⟨s, hs, hle h⟩
    refine ⟨hy', ?_⟩
    have h1 := (P.fv_ker v c ⟨_, hle h⟩).2 h
    rw [locExt_spec _ _ _ (P.pr_smul v c) y hy' s (hle h), map_smul, smul_eq_zero] at h1
    exact h1.resolve_left hs
  · rintro ⟨hy, h0⟩
    obtain ⟨s, hs, h⟩ := (mem_loc _ _ _).1 hy
    refine (mem_loc _ _ _).2 ⟨s, hs, (P.fv_ker v c ⟨_, h⟩).1 ?_⟩
    rw [locExt_spec _ _ _ (P.pr_smul v c) y hy s h, map_smul]
    change (D.fm u).fv i v c _ = 0 at h0
    rw [h0, smul_zero]
end GlobalTheory.LevelHecke
