-- Prove2me | solution 1 for GlobalTheory.Published.GreenModel.exists_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:14.483773+00:00
-- url     : https://prove2.me/submissions/7da37649-6aff-4750-880f-3b9ac495985f

import Mathlib
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.GreenModel
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq GlobalTheory.GLq.Model CategoryTheory
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.Published.GreenModel
theorem _root_.solution {x : Fbar g} (hx : x ^ (g ^ 1 - 1) = 1) :
    ∃ b : ZMod g, b ≠ 0 ∧ algebraMap (ZMod g) (Fbar g) b = x := by
  obtain ⟨r, hr⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod g)ˣ)
  have h0 : IsPrimitiveRoot r (g ^ 1 - 1) := by
    have : g ^ 1 - 1 = orderOf r := by
      rw [hr, Nat.card_eq_fintype_card, ZMod.card_units, pow_one]
    rw [this]; exact IsPrimitiveRoot.orderOf r
  have h1 : IsPrimitiveRoot (algebraMap (ZMod g) (Fbar g) r) (g ^ 1 - 1) :=
    (IsPrimitiveRoot.coe_units_iff.2 h0).map_of_injective (algebraMap (ZMod g) (Fbar g)).injective
  haveI : NeZero (g ^ 1 - 1) := ⟨(N_pos g one_pos).ne'⟩
  obtain ⟨k, -, rfl⟩ := h1.eq_pow_of_pow_eq_one hx
  exact ⟨(r : ZMod g) ^ k, pow_ne_zero _ r.ne_zero, map_pow _ _ _⟩
end GlobalTheory.Published.GreenModel
