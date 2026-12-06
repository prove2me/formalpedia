-- Prove2me | solution 1 for GlobalTheory.AdjVecLocal.onHalfAdj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:23:38.55873+00:00
-- url     : https://prove2.me/submissions/9f589775-b614-4a3a-9c6d-774d4452bee8

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Theorems.hex_4d.hex_a8.Thm_GlobalTheory_AdjVecLocal_frMapAdj_half
import Theorems.hex_95.hex_fe.Thm_GlobalTheory_AdjVecLocal_adjCo_eq
import Theorems.hex_1a.hex_84.Thm_GlobalTheory_AdjVecLocal_mem_int_of_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_09.hex_8c.Thm_GlobalTheory_SplitProjChart_chart_rdA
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdjVecLocal
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
namespace GlobalTheory.AdjVecLocal
theorem _root_.solution {v : FinPl D} {φ : SplitProj D v} {e : AE D} (he : IsIdemOf φ e) (PP : Formalism.L2.DIV.Pl D.host.E)
    (r : v.adicCompletionIntegers D.host.F →+* Formalism.L2.DIV.kP PP)
    (hr : ∀ (N : EAf D) (hN : N ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), ∃ h : rdE φ N ∈ v.adicCompletionIntegers D.host.F,
      r ⟨rdE φ N, h⟩ = Formalism.L2.DIV.resS D.host.F PP ⟨N, hN⟩)
    (Φ : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) → ℂ)
    (ω : Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP) → ℂ)
    (h0 : ∀ u, Φ u ≠ 0 → ∀ i j, u i j ∈ v.adicCompletionIntegers D.host.F)
    (h1 : ∀ y : Matrix (Fin S.rank) (Fin T.rank) (v.adicCompletionIntegers D.host.F),
      Φ (y.map (algebraMap _ (Fv D.host.F v))) = ω (y.map r)) :
    onHalfAdj φ S T (frCo φ βS) (frCo φ βT) e Φ = redFun S T βS βT (cA D e) PP ω := by
  funext x
  unfold onHalfAdj redFun
  rw [adjCo_eq S T βS βT φ (GlobalTheory.SplitProjChart.chart_rdA D v φ e he).2.1]
  by_cases hx : IsHalf (cA D e) x
  · rw [if_pos hx]
    by_cases hi : IsIntM (frMapAdj S T βS βT x)
    · rw [if_pos ⟨hx, hi⟩]
      choose h hh using fun i j => hr _ (hi i j)
      refine (h1 (Matrix.of fun i j => ⟨_, h i j⟩)).trans (congrArg ω (Matrix.ext fun i j => ?_))
      exact (hh i j).trans (by rw [redM, dif_pos (hi i j)])
    · rw [if_neg fun h => hi h.2]
      by_contra hne
      exact hi fun i j => mem_int_of_rdE he (frMapAdj_half S T βS βT hx i j) (h0 _ hne i j)
  · rw [if_neg hx, if_neg fun h => hx h.1]
end GlobalTheory.AdjVecLocal
