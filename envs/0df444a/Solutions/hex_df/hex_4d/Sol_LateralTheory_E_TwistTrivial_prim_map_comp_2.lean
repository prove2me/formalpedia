-- Prove2me | solution 2 for LateralTheory.E.TwistTrivial.prim_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:18.539462+00:00
-- url     : https://prove2.me/submissions/a45b6547-f15b-4e7a-80c9-be13ae09eeab

import Definitions.hex_a0.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LCIsoPf
import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.TwistTrivial
theorem solution {q : ℕ} {X Y S : Scheme.{0}} (ζ : Prim q Γ(S, ⊤)) (s : X ⟶ S) (f : Y ⟶ X) :
    (ζ.map s.appTop.hom).map f.appTop.hom = ζ.map (f ≫ s).appTop.hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
