-- Prove2me | solution 3 for DirectedMap.Dihomotopy.sourceToPath_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:12.996502+00:00
-- url     : https://prove2.me/submissions/0e3f149c-7959-4af0-b89a-1c152796bae2

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
set_option autoImplicit true
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)
theorem solution (s t : I) : SourceToPath γ (s, t) = γ (min s t) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold SourceToPath; try unfold min; first | rfl | simp_all | ring | omega | grind | aesop)
