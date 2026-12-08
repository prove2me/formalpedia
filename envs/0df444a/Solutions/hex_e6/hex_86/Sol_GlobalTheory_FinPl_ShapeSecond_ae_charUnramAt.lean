-- Prove2me | solution 1 for GlobalTheory.FinPl.ShapeSecond.ae_charUnramAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:40:17.975026+00:00
-- url     : https://prove2.me/submissions/75942fff-4022-4b77-80ec-d9969a3fbc78

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_0b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PZeroHyperbolicZeroEqOne
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AeCharUnramAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_CharFin_char_finUnit_finite_order
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_FinPl_AeUnit_eventually_incA_mul_mem_intAt
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ShapeSecond
variable {D : D7}
set_option maxHeartbeats 2000000
namespace GlobalTheory.FinPl.ShapeSecond
theorem _root_.solution (χ : (AE D)ˣ →* Circle) (hχ : Continuous χ) :
    ∀ᶠ v : GlobalTheory.FinPl.Pl D in Filter.cofinite, GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χ v := by
  obtain ⟨N, hN, hker, -⟩ := GlobalTheory.CharFin.char_finUnit_finite_order D χ hχ
  filter_upwards [GlobalTheory.FinPl.AeUnit.eventually_incA_mul_mem_intAt D (N : D.host.E)⁻¹] with v hv x h1 h2 h3 h4
  have ha : (x : AE D) - 1 ∈ GlobalTheory.FinPl.intAt D (· = v) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show infPart D ((x : AE D) - 1) = 0
      rw [RingHom.map_sub, h1, RingHom.map_one, sub_self]
    · refine (Submodule.mem_iInf _).2 fun w => ?_
      show GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.compFin D w.1 (finPart D ((x : AE D) - 1)) = 0
      rw [RingHom.map_sub, RingHom.map_sub, h2 w.1 w.2, RingHom.map_one, RingHom.map_one, sub_self]
    · rw [RingHom.map_sub, RingHom.map_one]
      exact sub_mem h3 (GlobalTheory.HeckeConj.one_mem_intAE D)
  have e : (x : AE D) - 1 = N • (incA D (N : D.host.E)⁻¹ * ((x : AE D) - 1)) := by
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (incA D), ← RingHom.map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), RingHom.map_one, one_mul]
  have key : ∃ z ∈ intAE D, finPart D (x : AE D) - 1 = N • z := by
    refine ⟨_, (hv _ ha).2, ?_⟩
    have e2 : finPart D ((x : AE D) - 1) = finPart D (x : AE D) - 1 := by rw [RingHom.map_sub, RingHom.map_one]
    rw [← e2]
    exact (congrArg (finPart D) e).trans ((finPart D).toAddMonoidHom.map_nsmul _ _)
  exact hker x ⟨h1, h3, h4⟩ key
end GlobalTheory.FinPl.ShapeSecond
