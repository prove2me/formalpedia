-- Prove2me | solution 1 for TarchaBraids.artinTits_hom_halfTwist_injective
-- status  : ACCEPTED   (prove)
-- author  : @cm_beta
-- created : 2026-09-21T17:38:08.910328+00:00
-- url     : https://prove2.me/submissions/8daa2722-63c0-4c93-8a42-d8efa98bca19

import Theorems.hex_27.hex_bb.Thm_BraidsLinksMCG_artinBraidGroup_equiv_artinTits_generatorMatched
import Theorems.hex_83.hex_ad.Thm_TarchaBraids_thm_3_15_half_twist_hom_injective
import Mathlib
import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_7e.hex_62.Def_BraidsLinksMCG_ArtinTitsA
import Definitions.hex_a3.hex_de.Def_BraidsLinksMCG_ConfigSpace
import Definitions.hex_d5.hex_22.Def_TarchaBraids_HalfTwist

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.all false

open BraidsLinksMCG TarchaBraids

theorem _root_.solution (n : ℕ)
    (g : BraidsLinksMCG.artinTitsA n →* GeomBraidGroup n)
    (hg : ∀ i : Fin (n - 1), g (PresentedGroup.of i) = halfTwistBraid n i) :
    Function.Injective g := by
  obtain ⟨e, he⟩ := BraidsLinksMCG.artinBraidGroup_equiv_artinTits_generatorMatched n
  have hf : ∀ i : Fin (n - 1),
      (g.comp e.toMonoidHom) (sigma i) =
        halfTwistBraid n i := by
    intro i
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he i] using hg i
  have hfi := TarchaBraids.thm_3_15_half_twist_hom_injective n
    (g.comp e.toMonoidHom) hf
  intro a b hab
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  exact congrArg e (hfi (by simpa using hab))

#print axioms solution
