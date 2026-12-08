-- Prove2me | solution 1 for GlobalTheory.LiftFrameMod.exists_idem_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:35:12.958479+00:00
-- url     : https://prove2.me/submissions/a45486cd-dec3-438f-b2ae-35e228d75617

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_f5.hex_15.Thm_GlobalTheory_LiftFrameMod_exists_inv_of_valued
import Theorems.hex_9b.hex_15.Thm_GlobalTheory_LiftFrameMod_quot_mem
import Theorems.hex_54.hex_64.Thm_GlobalTheory_LiftFrameMod_valued_one_sub
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_StdFrames_exists_idem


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
theorem _root_.solution (D : D7) {g : ℕ} (hg : g ≠ 0) :
    ∃ e c : Ef D, e * e = e ∧ e ∈ OA D ∧ (g : Ef D) * c = 1 ∧ c * (1 - e) ∈ OA D ∧
      ∀ a ∈ OA D, ∃ y ∈ OA D, (1 - e * g * a) * y = 1 := by
  obtain ⟨e, he, heO, he1, he0⟩ := exists_idem {Q : Pl D.host.E | (g : 𝓞 D.host.E) ∈ Q.asIdeal}
  obtain ⟨c, hc⟩ : ∃ c : Ef D, (g : Ef D) * c = 1 := by
    refine ⟨algebraMap D.host.E (Ef D) (g : D.host.E)⁻¹, ?_⟩
    rw [← map_natCast (algebraMap D.host.E (Ef D)), ← RingHom.map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hg),
      RingHom.map_one]
  exact ⟨e, c, he, heO, hc, quot_mem hc he1 he0, fun a ha => exists_inv_of_valued _ (valued_one_sub ha he1 he0)⟩
end GlobalTheory.LiftFrameMod
