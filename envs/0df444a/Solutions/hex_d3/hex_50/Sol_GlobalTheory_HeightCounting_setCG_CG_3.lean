-- Prove2me | solution 3 for GlobalTheory.HeightCounting.setCG_CG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:30.150925+00:00
-- url     : https://prove2.me/submissions/86651a1f-a3e7-41c8-8fe5-532e0eccba4b

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne
theorem solution (D : D7) (hE : IsEmpty D.nd.Loc) (K : CGK D.naut) : (setCG D hE K).naut.CG = K.CG := by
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
  | (try unfold setCG; try unfold naut.CG; try unfold K.CG; first | rfl | ring | abel | norm_num | simp_all | grind)
