-- Prove2me | solution 1 for GlobalTheory.LevelHecke.loc_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:39:17.381812+00:00
-- url     : https://prove2.me/submissions/a4bb8d1a-e835-41fe-b732-9856fc7d5a6c

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelHecke_mem_loc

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
namespace GlobalTheory.LevelHecke
theorem _root_.solution (res : R →+* k) (M : Submodule R V) (s : R) (x : V) (hs : res s ≠ 0) (h : s • x ∈ loc res M) :
    x ∈ loc res M := by
  obtain ⟨s', hs', h'⟩ := (mem_loc res M _).1 h
  exact (mem_loc res M x).2 ⟨s' * s, by rw [map_mul]; exact mul_ne_zero hs' hs, by rwa [mul_smul]⟩
end GlobalTheory.LevelHecke
