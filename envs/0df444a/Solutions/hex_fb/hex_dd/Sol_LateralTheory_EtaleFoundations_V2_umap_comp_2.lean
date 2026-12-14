-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.V2.umap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:11.378226+00:00
-- url     : https://prove2.me/submissions/8fe408fd-9cde-4a68-a83f-0f20a9ea46a5

import Mathlib
import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Definitions.hex_df.hex_bf.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeTwoValueOfRootsKum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.V2
theorem solution {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (u : (Γ(U, ⊤))ˣ) :
    Units.map k.appTop.hom.toMonoidHom (Units.map g.appTop.hom.toMonoidHom u) = Units.map (k ≫ g).appTop.hom.toMonoidHom u := by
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
  | (try unfold Units.map; try unfold k.appTop.hom.toMonoidHom; try unfold g.appTop.hom.toMonoidHom; first | rfl | ring | abel | norm_num | simp_all | grind)
