-- Prove2me | solution 1 for GlobalTheory.Ex.ThetaDescent.finite_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:09:55.428182+00:00
-- url     : https://prove2.me/submissions/d3fc5cfc-fd53-4058-946b-9c21f19d3be4

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaDescent
namespace GlobalTheory.Ex.ThetaDescent
theorem _root_.solution {La Q : Type} [AddCommGroup La] [Module.Finite ℤ La] [Group Q] {N : ℕ} (hN : N ≠ 0) (x : La → Q)
    (hadd : ∀ a b, x (a + b) = x a * x b) (hpow : ∀ a, x a ^ N = 1) : (Set.range x).Finite := by
  let φ : La →+ Additive Q := AddMonoidHom.mk' (fun a => Additive.ofMul (x a)) hadd
  let M : Submodule ℤ La := φ.ker.toIntSubmodule
  have hM : ∀ a, a ∈ M ↔ φ a = 0 := fun _ => Iff.rfl
  haveI : Finite (La ⧸ M) := Module.finite_of_fg_torsion _ fun q => by
    obtain ⟨a, rfl⟩ := M.mkQ_surjective q
    refine ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN)⟩, ?_⟩
    change M.mkQ ((N : ℤ) • a) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hM, natCast_zsmul, map_nsmul]
    exact hpow a
  refine (Set.finite_range fun q : La ⧸ M => x q.out).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨M.mkQ a, ?_⟩
  have h : (M.mkQ a).out - a ∈ M := (Submodule.Quotient.eq M).1 (Quotient.out_eq _)
  have e : (M.mkQ a).out = ((M.mkQ a).out - a) + a := (sub_add_cancel _ _).symm
  have h' : x ((M.mkQ a).out - a) = 1 := h
  show x _ = _
  rw [e, hadd, h', _root_.one_mul]
end GlobalTheory.Ex.ThetaDescent
