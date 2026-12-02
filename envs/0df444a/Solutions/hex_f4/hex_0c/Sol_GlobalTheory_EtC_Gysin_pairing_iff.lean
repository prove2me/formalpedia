-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.pairing_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:27:01.896994+00:00
-- url     : https://prove2.me/submissions/f7c0319a-0195-4d74-bf2c-ea95577241a4

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_e5.hex_05.Thm_GlobalTheory_EtC_Gysin_Ht_cast_cast
import Theorems.hex_3d.hex_03.Thm_GlobalTheory_EtC_Gysin_Ht_cast_self
import Theorems.hex_8e.hex_0a.Thm_GlobalTheory_EtC_Gysin_cup_cast_right
import Theorems.hex_56.hex_22.Thm_GlobalTheory_EtC_Gysin_Ht_castHom_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
variable {q : ℕ}
variable {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
  (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ)
variable {f dZ dX tZ tX b i}
namespace GlobalTheory.EtC.Gysin
theorem _root_.solution (a : Ht q (sch.obj Z) b i) (c : Ht q (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ))) :
    (∀ y, form f dZ dX tZ b i a y = pairing q dX tX c y) ↔
      ∀ y : Ht q (sch.obj X) (2 * dZ - b) (dZ - i),
        tX ((cup q c y).cast (by ring) (by ring)) = tZ ((cup q a (pull _ (sch.map f) _ _ y)).cast (by ring) (by ring)) := by
  constructor
  · intro h y
    have := h (y.cast (hm dZ dX b).symm (hj dZ dX i).symm)
    simp only [form, pairing, AddMonoidHom.comp_apply, Ht.castHom_apply, Ht.cast_cast, Ht.cast_self,
      cup_cast_right] at this
    exact this.symm
  · intro h y
    have := h (y.cast (hm dZ dX b) (hj dZ dX i))
    simp only [form, pairing, AddMonoidHom.comp_apply, Ht.castHom_apply, cup_cast_right, Ht.cast_cast] at this ⊢
    exact this.symm
end GlobalTheory.EtC.Gysin
