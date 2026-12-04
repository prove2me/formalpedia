-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.exists_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:34.959538+00:00
-- url     : https://prove2.me/submissions/bb7e0823-791d-4de8-b1a7-2fcb39863fd2

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable (D : D7)
namespace GlobalTheory.PendOf.Model
theorem _root_.solution {g : ℕ} [Fact g.Prime] {x : Fbar g} (hx : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime g ∧ x ^ m = 1 := by
  have hint : IsIntegral (ZMod g) x := Algebra.IsIntegral.isIntegral x
  have := IntermediateField.adjoin.finiteDimensional hint
  let K := IntermediateField.adjoin (ZMod g) {x}
  have : Finite K := Module.finite_of_finite (ZMod g)
  have := Fintype.ofFinite K
  let y : K := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun e => hx (congrArg Subtype.val e)
  have : CharP K g := charP_of_injective_algebraMap (algebraMap (ZMod g) K).injective g
  obtain ⟨n, -, hn⟩ := FiniteField.card K g
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  refine ⟨Fintype.card K - 1, by omega, ?_, ?_⟩
  · have : (Fintype.card K - 1).Coprime (Fintype.card K) :=
      (Nat.coprime_self_sub_left h1.le).mpr (Nat.coprime_one_left _)
    refine this.coprime_dvd_right ?_
    rw [hn]; exact dvd_pow_self _ n.ne_zero
  · exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one y hy)
end GlobalTheory.PendOf.Model
