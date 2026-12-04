-- Prove2me | solution 1 for GlobalTheory.FockSubstHarm.isLetters_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:09.817648+00:00
-- url     : https://prove2.me/submissions/f163f63a-48e4-4107-aa06-55ef7df34d32

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLettersHarmMemHHa
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_47.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockSubstitutionPreservesHarmonicLetterPolynomia
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_SmoothForms_RealPts_tauE_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_34.hex_23.Thm_GlobalTheory_StdRat_tauE_injective
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FockSubstHarm
namespace GlobalTheory.FockSubstHarm
theorem _root_.solution {D : D7} {H : Geo.Tor.Host D.host.E} (Dw : Datum H) {m n : ℕ}
    (hΨ : ∀ τ : D.host.E →+* ℂ, InPsi H τ ↔ ∃ ρ, τ = tauE D ρ) {lt lt' : LtN Dw n ≃ FVar D m n}
    (h : IsLetters Dw lt) (h' : IsLetters Dw lt') : lt = lt' := by
  refine Equiv.ext fun ℓ => ?_
  obtain ⟨hb, h1⟩ := h ℓ
  obtain ⟨hb', h1'⟩ := h' ℓ
  have hpsi : ∀ ρ, InPsi H (tauE D ρ) := fun ρ => (hΨ _).2 ⟨ρ, rfl⟩
  have hnot : ∀ ρ, ¬ InPsi H (ComplexEmbedding.conjugate (tauE D ρ)) := fun ρ hc =>
    (GlobalTheory.Harm.not_mem_hostType_iff H (ComplexEmbedding.conjugate (tauE D ρ))).2
      (by have e := ComplexEmbedding.involutive_conjugate _ (tauE D ρ); have := hpsi ρ; rw [← e] at this; exact this) hc
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h1' with ⟨e1', e2'⟩ | ⟨e1', e2'⟩
  · have hρ : (lt ℓ).1 = (lt' ℓ).1 := GlobalTheory.StdRat.tauE_injective D (e1.symm.trans e1')
    exact Prod.ext hρ (Prod.ext (Fin.ext (by omega)) (hb.trans hb'.symm))
  · exact absurd (e1 ▸ hpsi (lt ℓ).1 : InPsi H ℓ.1) (e1' ▸ hnot (lt' ℓ).1)
  · exact absurd (e1' ▸ hpsi (lt' ℓ).1 : InPsi H ℓ.1) (e1 ▸ hnot (lt ℓ).1)
  · have hρ : (lt ℓ).1 = (lt' ℓ).1 :=
      GlobalTheory.StdRat.tauE_injective D ((ComplexEmbedding.involutive_conjugate _).injective (e1.symm.trans e1'))
    exact Prod.ext hρ (Prod.ext (Fin.ext (by omega)) (hb.trans hb'.symm))
end GlobalTheory.FockSubstHarm
