-- Prove2me | solution 1 for LateralTheory.E.KillCokPf.Glue.et_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:04:48.487935+00:00
-- url     : https://prove2.me/submissions/a70b2c8e-8cb2-4097-beb1-45abbf16780c

import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Glue
namespace LateralTheory.E.KillCokPf.Glue
theorem _root_.solution {D : CommRingCat.{0}} {ι : Type} [Finite ι] (D₁ : ι → CommRingCat.{0}) (e : ∀ k, D ⟶ D₁ k)
    (he : ∀ k, Et (e k)) : Et (piMap D₁ e) := by
  letI : ∀ k, Algebra D (D₁ k) := fun k => (e k).hom.toAlgebra
  haveI : ∀ k, Algebra.Etale D (D₁ k) := he
  have h : Algebra.Etale D (∀ k, D₁ k) := inferInstance
  exact h
end LateralTheory.E.KillCokPf.Glue
