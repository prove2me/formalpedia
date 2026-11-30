-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.matS_at_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:21:40.248977+00:00
-- url     : https://prove2.me/submissions/8caed82c-b6f4-414a-b24e-b33685c3721b

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_d7.hex_57.Thm_Formalism_BasicNotions_D7_NuV_finrank
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.HN Formalism.LFunctionChainParameters.MatrixLatticeEstimates NumberField Matrix Module
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (η0 η1 e0 de : ℝ) (hd0 : 0 ≤ D.what₂.delp)
    (hall : (D.what₂.Dall : ℝ) ≤ (1 + η1) * D.what₂.Dstar)
    (hram : ∀ u, (D.duS u : ℝ) - ((D.mem u).A.du : ℝ) ≤ de * (D.duS u : ℝ))
    (hK : MatK_at D η0 e0) : MatS_at D η0 η1 e0 de := by
  obtain ⟨v, Y, Y', Ball, γ, Bf, Vr, m1, m2, m4, m5, m6, m7, k1, k2⟩ := hK
  have hκ : Fintype.card D.div.RR.ι = D.what₂.Drows := by
    rw [← Module.finrank_eq_card_basis D.div.RR.b, D.RRV_finrank]
  have hle : D.what₂.Drows ≤ D.what₂.Dall := by
    have h1 := D.what₂.D_eq
    have h2 : (0 : ℝ) ≤ (D.what₂.Dall : ℝ) := Nat.cast_nonneg _
    have h3 : (D.what₂.Drows : ℝ) ≤ (D.what₂.Dall : ℝ) := by rw [h1]; nlinarith
    exact_mod_cast h3
  have hα : Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) = D.what₂.Dall := by
    rw [Fintype.card_sum, Fintype.card_fin, hκ]; omega
  have hι : ∀ u, Fintype.card (D.div.Nu u).ι = (D.mem u).A.du := fun u => by
    rw [← Module.finrank_eq_card_basis (D.div.Nu u).b, D.NuV_finrank u]
  refine ⟨Fin (D.what₂.Dall - D.what₂.Drows), inferInstance, inferInstance, v, Y, Y', Ball, γ, fun u => Fin (D.duS u),
    fun _ => inferInstance, fun _ => inferInstance, Bf, Vr, m1, m2, ?_, m4, m5, m6, m7, fun u => Fintype.card_fin _, ?_,
    ?_, ?_, ?_⟩
  · rw [hα, hκ, D.what₂.D_eq]
  · unfold RsG
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [Fintype.card_fin, hι u]
    exact hram u
  · intro u u' huu
    rw [Fintype.card_fin, Fintype.card_fin]
    exact k1 u u' huu
  · intro u
    rw [Fintype.card_fin]
    exact k2 u
  · rw [hα]; exact hall
end Formalism.MainNotions.Lnk
