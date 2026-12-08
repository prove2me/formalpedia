-- Prove2me | solution 3 for GroundTheory.LocalField.EqualChar.laurentEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:34.758497+00:00
-- url     : https://prove2.me/submissions/650fe988-d6ab-4ef4-aca2-670062794e38

import Mathlib
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_73.hex_7f.Def_GroundTheory_LocalFields_ExamplesTeichmuller
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial IsLocalRing Topology Filter WithZero HahnSeries
open GroundTheory.LocalField.EqualChar
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
theorem solution (x : 𝓀[K]⸨X⸩) : laurentEquiv K p x = laurentHom K p x := by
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
  | (try unfold laurentEquiv; try unfold laurentHom; first | rfl | simp_all | ring | omega | grind | aesop)
