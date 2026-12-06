-- Prove2me | solution 1 for GlobalTheory.TraceLattice.mv_series
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:28.097795+00:00
-- url     : https://prove2.me/submissions/26939d14-f6ef-4d99-b789-7fe5bb2c8c35

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelCoverDatumSimilitudeAdjointTransport
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqOfForallAlgClosed
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetCharacterReductionInvariant
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_db.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RhoWApply
import Theorems.hex_6f.hex_51.Thm_GlobalTheory_OnTies_IsRightMul_mul
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_2d.hex_b3.Thm_GlobalTheory_T_actLev_full_level_group_framedPoints
import Theorems.hex_87.hex_fa.Thm_GlobalTheory_TraceLattice_char_eq_one_of_detOne
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_TraceLattice_exists_const
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_TraceLattice_exists_isSeries
import Theorems.hex_5f.hex_af.Thm_GlobalTheory_TraceLattice_exists_rightMul
import Theorems.hex_35.hex_5b.Thm_GlobalTheory_TraceLattice_not_three_dvd_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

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
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.ShortMove
open scoped TensorProduct
variable {D : D7}
variable {j : ℕ} {w : WeightFamilies.Wt D j}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
theorem solution (T : Full D) (hT : LawsFull T) (hj : InR D j) (hxi : TwistTrivialOnRational T j) (hw : D.R.r ≤ w.n)
    {γ : LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l} (hγ : DetOne γ) {Λ N P x x' f f'}
    (hG : GoodDatum T.toTop j w Λ N P) (hx : IsRightMul γ x' x) (hf : IsSeries T.toTop j w Λ N P x f)
    (hf' : IsSeries T.toTop j w Λ N P x' f') : mv T.toTop j γ f = f' := by
  choose u hu0 hu using exists_const (w := w) T hT hj hxi hw
  rw [hu γ _ _ _ _ _ _ _ hG hx hf hf']
  by_cases h0 : f' = 0
  · rw [h0, smul_zero]
  have hAct := GlobalTheory.T.actLev_full_level_group_framedPoints D T.Q j (rank_eq hT.p.pins hj) hT.p.pins.2.1.2
  have hmul : ∀ a b, u (a * b) = u a * u b := fun a b => by
    obtain ⟨x₁, r₁, a₁⟩ := exists_rightMul a hf'.1
    obtain ⟨x₂, r₂, a₂⟩ := exists_rightMul b a₁
    obtain ⟨f₁, s₁⟩ := exists_isSeries hT.sh hj hG a₁
    obtain ⟨f₂, s₂⟩ := exists_isSeries hT.sh hj hG a₂
    have e : mv T.toTop j (a * b) f₂ = mv T.toTop j a (mv T.toTop j b f₂) :=
      actL_mul _ _ _ hAct.total hAct.func hAct.mul a b s₂.2.1.1
    rw [hu _ _ _ _ _ _ _ _ hG (r₁.mul r₂) s₂ hf', hu _ _ _ _ _ _ _ _ hG r₂ s₂ s₁, map_smul,
      hu _ _ _ _ _ _ _ _ hG r₁ s₁ hf', smul_smul, mul_comm] at e
    exact smul_left_injective _ h0 e
  have h1 := char_eq_one_of_detOne (not_three_dvd_level hT.p)
    (MonoidHom.mk' (fun a => Units.mk0 (u a) (hu0 a)) fun a b => Units.ext (hmul a b)) hγ
  rw [show u γ = 1 from congrArg Units.val h1, one_smul]
