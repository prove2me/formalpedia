-- Prove2me | solution 1 for GlobalTheory.Core.Rk.KerSplit.sphSec_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:14.177224+00:00
-- url     : https://prove2.me/submissions/88fddf2f-0be9-4ac5-a349-6996d496e858

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasIwasawaDecompositionDoubledSplitPlace
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqMulOfSplitStatement
import Definitions.hex_e5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpowStatement
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubledUnitaryChartSplitPlaceStatement
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralKeepsDoublingDiagonalAdicCompletioStatement
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalSectionGraphSplitPlace
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_Core_Rk_KerSplit_char_value
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_16.hex_48.Thm_GlobalTheory_Core_Rk_IwSplit_isSelfDualAt_of_isSelfDualC
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
import Theorems.hex_d3.hex_b4.Thm_GlobalTheory_Doubling_mem_degPSH
import Theorems.hex_3c.hex_fc.Thm_GlobalTheory_LFun_ResEta_val_mul_val
import Theorems.hex_5a.hex_0d.Thm_GlobalTheory_LFun_SplitChart_exists_conj_place
import Theorems.hex_d7.hex_08.Thm_GlobalTheory_LFun_resEta_iff
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_Orb_isHermND_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_T_exists_doubled_unitary_chart_split_place
import Theorems.hex_00.hex_71.Thm_GlobalTheory_T_exists_integral_keepsDoublingDiagonal_adicCompletion
import Theorems.hex_ad.hex_1f.Thm_GlobalTheory_VolHeckeCompare_resEta_iff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.KerSplit
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt)
open GlobalTheory.LFun (locChar IsSplitChart IsInertChart KGL UnrAt)
set_option maxHeartbeats 1600000
namespace GlobalTheory.Core.Rk.KerSplit
theorem _root_.solution : ∀ (D : D7) (A : HSp D) (L : Lat A), IsSelfDualC A L → ∀ (χ : (AE D)ˣ →* Circle) (b : ℕ), ResEta D χ b → ∀ v : FinPl D, Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v → (∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) = v → UnrAt χ w) → ∀ (s : ℂ) (φ : Gv (dblSp A) v → ℂ), IsSphSecAt A L v χ⁻¹ s φ → ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v) (e : Gv A v ≃* GL (Fin A.rank) (w.adicCompletion D.host.E)), IsSplitChart D.sp.cm.sig A.gram L h e → ∀ ϖ, IsUnifV D.host.E w ϖ → ∀ (d : Fin A.rank → ℤ) (t : GL (Fin A.rank) (w.adicCompletion D.host.E)), t.1 = Matrix.diagonal (fun i => ϖ ^ d i) → ∀ k₁ ∈ KGL w A.rank, ∀ k₂ ∈ KGL w A.rank, φ (ioAt A v (e.symm (k₁ * t * k₂))) = (((GlobalTheory.LFun.val χ w)⁻¹ : ℂˣ) : ℂ) ^ (∑ i, d i) * (qV D.host.E w : ℂ) ^ (-((A.rank : ℂ) / 2 + s) * ((∑ i, |d i| : ℤ) : ℂ)) := by
  intro D A L hL χ b hχ v hv hU s φ hφ w h e he ϖ hϖ d t ht k₁ hk₁ k₂ hk₂
  haveI := hL.1
  have hc := isCMExt_host D
  obtain ⟨w', hne, hall, -⟩ := GlobalTheory.LFun.SplitChart.exists_conj_place hc h hv
  have h' : w'.under (𝓞 D.host.F) = v := (hall w').2 (Or.inr rfl)
  have hm : GlobalTheory.LFun.val χ w * GlobalTheory.LFun.val χ w' = 1 :=
    GlobalTheory.LFun.ResEta.val_mul_val hc.2.2.1 ((GlobalTheory.LFun.resEta_iff χ _).1 hχ) hne h h' (hU w h) (hU w' h')
  obtain ⟨f, hfK, hfi, hfP, hfa⟩ := GlobalTheory.T.exists_doubled_unitary_chart_split_place _ _ _ hc A.rank A.gram (GlobalTheory.Doubling.isHermND_gram A) (dblSp A).gram
    (gram_hdbl A) L v w h hv (IwSplit.isSelfDualAt_of_isSelfDualC hL v) e he
  obtain ⟨κ, hκ, hP, hl, hq⟩ := GlobalTheory.T.exists_integral_keepsDoublingDiagonal_adicCompletion _ w A.rank ϖ hϖ d t k₁ k₂ ht hk₁ hk₂
  have hp : f (ioAt A v (e.symm (k₁ * t * k₂)) * f.symm κ) = blkGL finSumFinEquiv (k₁ * t * k₂, 1) * κ := by
    rw [map_mul, f.apply_symm_apply, ioAt, hfi, e.apply_symm_apply, map_one]
  rw [← hp] at hP hl hq
  rw [← hφ.2.1 (f.symm κ) ((hfK _).2 (by rwa [f.apply_symm_apply]))]
  generalize ioAt A v (e.symm (k₁ * t * k₂)) * f.symm κ = g at hP hl hq ⊢
  obtain ⟨ha, ha'⟩ := hfa ⟨g, (hfP g).2 hP⟩
  have ha' := ha' w' h' hne
  have law := (mem_degPSH.1 hφ.1).1 ⟨g, (hfP g).2 hP⟩ 1
  generalize aH _ D.sp.cm.sig (dblSp A).gram ⟨g, (hfP g).2 hP⟩ = x at ha ha' law
  have o1 : Formalism.UG.ordL (GlobalTheory.LFun.toCompl h x.1) = ∑ i, max (d i) 0 := by rw [ha]; exact hl
  have o2 : Formalism.UG.ordL (GlobalTheory.LFun.toCompl h' x.1) = -∑ i, min (d i) 0 := by rw [ha']; exact congrArg _ hq
  rw [mul_one, hφ.2.2, mul_one] at law
  refine law.trans ?_
  rw [add_comm ((A.rank : ℂ) / 2) s]
  exact char_value hc h h' hne hall (hU w h) (hU w' h') hm d x o1 o2 _
end GlobalTheory.Core.Rk.KerSplit
