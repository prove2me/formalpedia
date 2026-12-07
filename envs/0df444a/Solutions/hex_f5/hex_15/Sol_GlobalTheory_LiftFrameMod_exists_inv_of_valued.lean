-- Prove2me | solution 1 for GlobalTheory.LiftFrameMod.exists_inv_of_valued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:41:13.177857+00:00
-- url     : https://prove2.me/submissions/37e995a6-7425-4034-b702-d0c1fb571b9b

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsMod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_66.hex_71.Thm_GlobalTheory_StdFrames_cpt_ext
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_StdFrames_toAd_spec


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
theorem _root_.solution {D : D7} (z : Ef D) (h : ∀ Q : Pl D.host.E, Valued.v (cpt Q z) = 1) :
    ∃ y ∈ OA D, z * y = 1 := by
  have hi : ∀ Q : Pl D.host.E, (cpt Q z)⁻¹ ∈ Q.adicCompletionIntegers D.host.E := fun Q => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, h, inv_one]
  obtain ⟨y, hy⟩ := GlobalTheory.AdeleBaseChange.map_surjective (toAd_spec D)
    (⟨fun Q => (cpt Q z)⁻¹, Filter.Eventually.of_forall hi⟩ : FiniteAdeleRing (𝓞 D.host.E) D.host.E)
  have h1 : ∀ Q : Pl D.host.E, cpt Q y = (cpt Q z)⁻¹ := fun Q => by
    change toAd D y Q = _
    rw [hy]
    rfl
  refine ⟨y, (mem_OA_iff y).2 fun Q => h1 Q ▸ hi Q, cpt_ext fun Q => ?_⟩
  rw [RingHom.map_mul, RingHom.map_one, h1, mul_inv_cancel₀]
  intro h0
  have := h Q
  rw [h0, Valuation.map_zero] at this
  exact zero_ne_one this
end GlobalTheory.LiftFrameMod
