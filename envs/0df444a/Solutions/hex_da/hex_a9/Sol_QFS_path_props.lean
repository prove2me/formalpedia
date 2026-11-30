-- Prove2me | solution 1 for QFS.path_props
-- status  : ACCEPTED   (prove)
-- author  : @wamlart
-- created : 2026-09-06T05:18:28.931506+00:00
-- url     : https://prove2.me/submissions/2a2d1fe2-5c8e-4cd2-85d9-be9b310757cd

import Theorems.hex_e3.hex_14.Thm_QFS_path_props_long


import Definitions.hex_36.hex_b6.Def_QFS_Translate
import Definitions.hex_ba.hex_0d.Def_QFS_Defs
import Definitions.hex_58.hex_7f.Def_QFS_ConeGap
import Definitions.hex_a6.hex_47.Def_QFS_RefCones
import Definitions.hex_4f.hex_29.Def_QFS_Section4
import Definitions.hex_60.hex_2d.Def_QFS_Cubes
import Definitions.hex_88.hex_c9.Def_QFS_Section3
import Definitions.hex_bb.hex_3b.Def_QFS_Section5
import Definitions.hex_ab.hex_00.Def_QFS_Renormalization
import Definitions.hex_ad.hex_eb.Def_QFS_FirstJump
import Definitions.hex_2e.hex_c2.Def_QFS_Assembly
import Definitions.hex_19.hex_ee.Def_QFS_PathAssembly
import Definitions.hex_3c.hex_cc.Def_QFS_BlockPaths
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open Real Set Metric

open QFS

variable {d : ℕ}


set_option autoImplicit false

theorem solution (hd : 1 ≤ d) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ π / 2) (R₀ : ℝ) :
    PathPropsHolds d ϑ R₀ := by
  obtain ⟨N, M, lam, hN, hM, hlam, hp⟩ := QFS.path_props_long hd hϑ hϑ' R₀
  refine ⟨N, M, lam, hN, hM, hlam, fun Γ hΓ => ?_⟩
  obtain ⟨p, h1, h2, h3⟩ := hp Γ hΓ
  exact ⟨p, h1, h2, fun x y D hD => ⟨(h3 x y D hD).1, (h3 x y D hD).2.1⟩⟩
#print axioms solution
