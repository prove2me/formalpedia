-- Prove2me | solution 1 for GlobalTheory.RestDegree.kappa_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:35.239207+00:00
-- url     : https://prove2.me/submissions/3624cbbb-8d55-4ec9-bacf-6a3f9c283928

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds
import Theorems.hex_ec.hex_6a.Thm_Formalism_BasicNotions_DV_aPlusQ_eq
import Theorems.hex_5f.hex_4e.Thm_Formalism_MainNotions_DIV_Cons_even_nV
import Theorems.hex_6b.hex_2a.Thm_Formalism_MainNotions_DIV_Cons_kaWt_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
open GlobalTheory GlobalTheory.RestDegree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (j : ℕ)
namespace GlobalTheory.RestDegree
theorem _root_.solution (hj : InR D j) (τ : D.what₂.Tau) :
    (ext0 ((kaR Tp hK j).aP τ) 0 : ℝ) - ext0 ((kaR Tp hK j).aP τ) (D.R.k - 2) ≤ L.Sc := by
  have h1 := hj.1
  have h2 := hj.2
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hs : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have big : ∀ (i : ℕ) (hi : i < D.R.k - 1), (ext0 ((kaR Tp hK j).aP τ) i : ℝ) =
      (((D.hc τ).v ⟨i, hi⟩ : ℚ) : ℝ) + ((DV.eQ D j τ : ℚ) : ℝ) - ((D.R.k : ℝ) + j - 1 - 1 - i) - ((D.R.t : ℝ) + 1) / 2 := by
    intro i hi
    have hi' : i < (D.R.sigW j).1 := by omega
    have e1 := kaWt_big D hK (even_nV Tp) j h1 h2 τ ⟨i, hi'⟩
    have e2 := (hK j h1 h2 τ).1 ⟨i, hi'⟩
    rw [← e1, DV.aPlusQ_eq] at e2
    unfold DV.sigPar at e2
    rw [dif_pos hi] at e2
    have e3 := congrArg (fun q : ℚ => (q : ℝ)) e2
    push_cast at e3
    unfold ext0 kaR
    rw [dif_pos hi']
    exact e3
  rw [big 0 (by omega), big (D.R.k - 2) (by omega)]
  have a1 := (L.cloud_v τ ⟨0, by omega⟩).2
  have a2 := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).1
  have a3 : (0 : ℝ) ≤ ((D.R.k - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at a1 a2 ⊢
  linarith
end GlobalTheory.RestDegree
