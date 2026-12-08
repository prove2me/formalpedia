-- Prove2me | solution 1 for GlobalTheory.LiftFrameMod.idem_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:03:05.656618+00:00
-- url     : https://prove2.me/submissions/7e244cab-5942-42b5-8ce1-14f7a5e18b71

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_fa.hex_e8.Thm_GlobalTheory_LiftFrameMod_coe_one_sub
import Theorems.hex_ae.hex_4a.Thm_GlobalTheory_LiftFrameMod_one_sub_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftFrameMod
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices
namespace GlobalTheory.LiftFrameMod
theorem _root_.solution {A : Type} [CommRing A] (S : Subring A) {g : ℕ}
    (h : ∃ e c : A, e * e = e ∧ e ∈ S ∧ (g : A) * c = 1 ∧ c * (1 - e) ∈ S ∧
      ∀ a ∈ S, ∃ y ∈ S, (1 - e * g * a) * y = 1) :
    ∃ e t : S, e * e = e ∧ 1 - e = g * t ∧ ∀ a : S, IsUnit (1 - e * g * a) := by
  obtain ⟨e, c, he, heS, hc, ht, hu⟩ := h
  refine ⟨⟨e, heS⟩, ⟨_, ht⟩, Subtype.ext he, one_sub_eq S hc heS ht, fun a => ?_⟩
  obtain ⟨y, hy, h⟩ := hu a a.2
  refine IsUnit.of_mul_eq_one ⟨y, hy⟩ (Subtype.ext ?_)
  rw [MulMemClass.coe_mul, coe_one_sub]
  exact h
end GlobalTheory.LiftFrameMod
