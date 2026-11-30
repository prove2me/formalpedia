-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimLocPf.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:52.424307+00:00
-- url     : https://prove2.me/submissions/964f5fe6-93b3-4ada-80b8-1b7db756c50d

import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Theorems.hex_3e.hex_9b.Thm_LateralTheory_EtaleFoundations_PrimLocPf_ring_core
import Theorems.hex_08.hex_b0.Thm_LateralTheory_EtaleFoundations_PrimLocPf_affine_nbhd
import Theorems.hex_b1.hex_cc.Thm_LateralTheory_EtaleFoundations_PrimLocPf_cyc_pow_eq_one
import Theorems.hex_b5.hex_e4.Thm_LateralTheory_EtaleFoundations_PrimLocPf_mono_unit
import Theorems.hex_05.hex_1d.Thm_LateralTheory_EtaleFoundations_etale_sheaf_section_locally_iff_of_presheaf_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocPf
namespace LateralTheory.EtaleFoundations.PrimLocPf
theorem _root_.solution (q : ℕ) [NeZero q] (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)) :
    Loc U fun _ g => ∃ a : (ZMod q)ˣ, g.appTop.hom ξ.1 = g.appTop.hom ζ.1 ^ (a : ZMod q).val := by
  rw [etale_sheaf_section_locally_iff_of_presheaf_facts U _ (mono_unit ξ.1 ζ.1)]
  intro y
  obtain ⟨n, hn, s, hs, hsx, hζK⟩ := ring_core (U.Γevaluation y).hom q ζ.2.1 ζ.1 ξ.1 ζ.2.2
    (cyc_pow_eq_one q ξ.1 ξ.2.2)
  obtain ⟨-, -, -, -, -, hξK⟩ := ring_core (U.Γevaluation y).hom q ξ.2.1 ξ.1 ξ.1 ξ.2.2
    (cyc_pow_eq_one q ξ.1 ξ.2.2)
  have hφ : (U.Γevaluation y).hom ξ.1 = (U.Γevaluation y).hom ζ.1 ^ n := by
    have h := congrArg (U.Γevaluation y).hom hsx
    rw [map_mul, map_sub, map_pow, map_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs)
  have hcop : n.Coprime q := (hζK.pow_iff_coprime (Nat.pos_of_neZero q) n).mp (hφ ▸ hξK)
  have hy : y ∈ U.basicOpen s :=
    (U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) y trivial s).mp hs
  obtain ⟨V, g, hV, hg, hyr, hu⟩ := affine_nbhd U s y hy
  refine ⟨V, g, hV, hg, hyr, ZMod.unitOfCoprime n hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  have h := congrArg g.appTop.hom hsx
  rw [map_mul, map_sub, map_pow, map_zero] at h
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp h)
end LateralTheory.EtaleFoundations.PrimLocPf
