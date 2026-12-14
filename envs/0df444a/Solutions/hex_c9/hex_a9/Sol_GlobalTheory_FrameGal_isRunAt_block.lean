-- Prove2me | solution 1 for GlobalTheory.FrameGal.isRunAt_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:33:13.697056+00:00
-- url     : https://prove2.me/submissions/1ebee9de-8bf3-4613-9f8e-01a11580e312

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_41.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationOfHyp
import Definitions.hex_50.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeGtTwoBounds
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphyStatement
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_e4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStatementOfSmall
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_FrameGal_drops
import Theorems.hex_a6.hex_11.Thm_GlobalTheory_FrameGal_wAt_of_lt
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGal
open Formalism.BasicNotions Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds GlobalTheory.GalDef
namespace GlobalTheory.FrameGal
theorem _root_.solution {T : Type} {P : Par} {W : Wts T} (hP : P.Hyp) (hL : P.Large) (hW : W.Ok P) (τ : T) (lam : DomWeight P.Nr) (s : ℤ)
    (h : ∀ a, lam.w a = (W.lam τ a : ℤ) + s) :
    IsRunAt lam (kc P + W.j τ) P.t ∧ wAt lam (kc P + W.j τ) = W.bot P τ + s - P.Nr + (kc P + W.j τ + P.t : ℕ) := by
  have hrows := hW.what₂ τ
  have ht := hP.t_ge
  have hw : ∀ k, k < P.Nr → wAt lam k = (W.lam τ k : ℤ) + s := fun k hk => by rw [wAt_of_lt _ hk, h]
  obtain ⟨d1, d2⟩ := drops hP hL hW τ
  refine ⟨⟨by omega, fun k a b => ?_, fun a => ?_, fun a => ?_⟩, ?_⟩
  · rw [hw _ (by omega), hw _ (by omega), hW.block τ k a b]
  · rw [hw _ (by omega), hw _ (by omega)]
    have := d1 a
    omega
  · rw [hw _ (by omega), hw _ (by omega)]
    have := d2 a
    omega
  · rw [hw _ (by omega)]
    unfold Wts.bot Wts.U Formalism.CohomologicalDescent.UnitNormBounds.UN
    rw [hW.block τ (kc P + W.j τ + P.t - 1) (by omega) (by omega)]
    omega
end GlobalTheory.FrameGal
