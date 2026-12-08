-- Prove2me | solution 3 for UpperTheory.V.Ws.PD.map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:01.858714+00:00
-- url     : https://prove2.me/submissions/deed1358-33e9-4890-b0a1-a61a596530f1

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {ι Γ R R' R'' : Type} [Group Γ] [CommRing R] [CommRing R'] [CommRing R'']
theorem solution (P : PD ι Γ R) (f : R →+* R') (g : R' →+* R'') : (P.map f).map g = P.map (g.comp f) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold P.map; try unfold map; try unfold g.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
