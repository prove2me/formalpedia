-- Prove2me | solution 1 for GlobalTheory.AnValAd.adjoint_series_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:34.913788+00:00
-- url     : https://prove2.me/submissions/5f184b3b-e4b4-4779-9e3e-d70a5f3f18b4

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_b4.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameAdjointnessSeriesTrivial
import Theorems.hex_df.hex_a0.Thm_GlobalTheory_AnValAd_jetN_coord
import Theorems.hex_79.hex_94.Thm_GlobalTheory_AnValAd_subst_X_eq
import Theorems.hex_a6.hex_81.Thm_GlobalTheory_AnValAd_mk_psIn_lin
import Theorems.hex_12.hex_26.Thm_GlobalTheory_AnValAd_jetMap_unique
import Theorems.hex_96.hex_91.Thm_GlobalTheory_AnValAd_sameSum_cancel
import Theorems.hex_9c.hex_fb.Thm_GlobalTheory_AnValAd_scaleGen_one
import Theorems.hex_13.hex_56.Thm_GlobalTheory_AnValAd_pairL_apply
import Theorems.hex_55.hex_a9.Thm_GlobalTheory_AdjRead_exists_adj_reading_one
import Theorems.hex_f9.hex_db.Thm_GlobalTheory_AnValJetGlob_jetRd_pullGen
import Theorems.hex_ed.hex_0e.Thm_GlobalTheory_AnVal_JetCorr_corr_of_jetRd
import Theorems.hex_03.hex_64.Thm_GlobalTheory_AnVal_jetPts_jetMap
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_AnVal_jetRd_mul_inv_pow
import Theorems.hex_3e.hex_31.Thm_GlobalTheory_JetLinSub_jetRd_linSubst
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnValAd
namespace GlobalTheory.AnValAd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra c.F ℂ] [StarRing (𝓞 E)] (y : FrPt Xo c ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (el : Fin g ≃ Lt1 Dw) (Φ : AnPt y g ty el), Φ.toAnFr.Imm → (∀ a : 𝓞 E, star a = H.bar a) → ∀ e : ∀ m, FrTy y g Φ.jx m, Φ.IsAnE e → ∀ a : 𝓞 E, ∃ wL : LB.Gen (LB.LinComb Xo.univ.t.PP.L (Sum.elim (cφ ![fst Xo.univ.t.G Xo.univ.t.G, snd Xo.univ.t.G Xo.univ.t.G ≫ Xo.univ.t.act.act (H.bar a)]) (cφ ![fst Xo.univ.t.G Xo.univ.t.G ≫ Xo.univ.t.act.act a, snd Xo.univ.t.G Xo.univ.t.G])) (Sum.elim (cε 2) fun I => -cε 2 I)), wL.IsGen ∧ ∀ m, ∃ u : (Jet ℂ (Fin 2 × Fin g) m)ˣ, (u : Jet ℂ (Fin 2 × Fin g) m) = psJet m ((anFB ty).ad a) ∧ LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _ (LB.mulGen Xo.univ.t.PP.L _ _ _ _ (LB.pullGen Xo.univ.t.PP.L _ _ wL (lift (jpt y g Φ.jx m (0 : Fin 2)) (jpt y g Φ.jx m (1 : Fin 2))).left) (pe y g Φ.jx e m ![fun j => psIn g m ![0] ((anFB ty).A.act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)])) (scaleGen _ _ (unitΓ u) (pe y g Φ.jx e m ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn g m ![1] ((anFB ty).A.act (H.bar a) j)])) := by
  intro E _ _ _ H Dw l Xo c _ _ y g ty el Φ hImm hstar e he a
  have h3 : ∀ (b : 𝓞 E) (j : Fin g), (anFB ty).A.act b j =
      MvPowerSeries.C (ty j (b : E)) * MvPowerSeries.X ((0 : Fin 1), j) := by
    intro b j
    rfl
  have h5 : ∀ m : ℕ, psJet m (1 : MvPowerSeries (Fin 2 × Fin g) ℂ) = 1 := by
    intro m
    unfold psJet psTrunc
    rw [Finset.sum_eq_single 0]
    · rw [MvPowerSeries.coeff_zero_one, ← MvPolynomial.C_apply, map_one, map_one]
    · intro b _ hb
      rw [MvPowerSeries.coeff_one, if_neg hb, map_zero]
    · intro h0
      exfalso
      apply h0
      simp [degLE]
      exact ⟨fun _ => 0, by ext i; simp⟩
  obtain ⟨wL, hwL, hread⟩ := GlobalTheory.AdjRead.exists_adj_reading_one E H Dw l Xo c y g ty el Φ a
  refine ⟨wL, hwL, fun m => ⟨1, ?_, ?_⟩⟩
  · rw [show (anFB ty).ad a = 1 from rfl, h5, Units.val_one]
  rw [scaleGen_one]
  obtain ⟨hJ, -, hMul, -, -⟩ := GlobalTheory.AnVal.jetPts_jetMap E H Dw l Xo c y g ty el Φ 2 m
  obtain ⟨-, hq, hlift⟩ := hMul (jpt y g Φ.jx m 0) (jpt y g Φ.jx m 1) (LinearMap.proj 0) (LinearMap.proj 1)
    (hJ 0) (hJ 1)
  have R1 := GlobalTheory.AnValJetGlob.jetRd_pullGen _ _ _ _ g Φ.toAnFr 2 m _ _ _ _ wL
    (Sum.elim (fun I => psumL 2 g I ∘ₗ pairL LinearMap.id (tyAct ty (H.bar a)))
      (fun I => psumL 2 g I ∘ₗ pairL (tyAct ty a) LinearMap.id)) _ hq (fun v => by
        have h := hread (colsOf 2 g v 0) (colsOf 2 g v 1)
        have hp : (fun k => (Sum.elim (fun I => psumL 2 g I ∘ₗ pairL LinearMap.id (tyAct ty (H.bar a)))
            (fun I => psumL 2 g I ∘ₗ pairL (tyAct ty a) LinearMap.id) :
              ULift.{0} (Finset (Fin 2)) ⊕ ULift.{0} (Finset (Fin 2)) → (Fin 2 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) k
              (colsOf 2 g v)) =
            Sum.elim (fun I => psumL 2 g I ![colsOf 2 g v 0, tyAct ty (H.bar a) (colsOf 2 g v 1)])
              (fun I => psumL 2 g I ![tyAct ty a (colsOf 2 g v 0), colsOf 2 g v 1]) := by
          funext k
          rcases k with I | I <;> simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, pairL_apply,
            LinearMap.id_apply]
        rw [hp]
        exact h)
  rw [← hlift] at R1
  have hσA : ∀ p : Fin 2 × Fin g, (jetSubstP m (fun p => ![fun j => psIn g m ![0] ((anFB ty).A.act a j),
      fun j => MvPolynomial.X ((1 : Fin 2), j)] p.1 p.2) : Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
      (psJet m (MvPowerSeries.X p)) = jetN m (fun w => pairL (tyAct ty a) LinearMap.id w p.1 p.2) := by
    rintro ⟨i, j⟩
    fin_cases i
    · show (jetSubstP m _ : Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
        (psJet m (MvPowerSeries.X ((0 : Fin 2), j))) = jetN m (fun w => pairL (tyAct ty a) LinearMap.id w 0 j)
      rw [subst_X_eq]
      · show Ideal.Quotient.mk _ (psIn g m ![0] ((anFB ty).A.act a j)) = _
        have hw : (fun w : Fin 2 → Fin g → ℂ => pairL (tyAct ty a) LinearMap.id w 0 j) =
            fun w => ty j (a : E) * w 0 j := by
          funext w
          simp [pairL_apply, tyAct]
        rw [hw, jetN_coord, h3, mk_psIn_lin]
      · show MvPolynomial.constantCoeff (psIn g m ![0] ((anFB ty).A.act a j)) = 0
        rw [h3]
        unfold psIn psTrunc
        simp
        apply Finset.sum_eq_zero
        intro e _
        rw [MvPolynomial.constantCoeff_monomial]
        split_ifs with he
        · subst he
          simp
        · rfl
    · show (jetSubstP m _ : Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
        (psJet m (MvPowerSeries.X ((1 : Fin 2), j))) = jetN m (fun w => pairL (tyAct ty a) LinearMap.id w 1 j)
      rw [subst_X_eq]
      · show Ideal.Quotient.mk _ (MvPolynomial.X ((1 : Fin 2), j)) = _
        have hw : (fun w : Fin 2 → Fin g → ℂ => pairL (tyAct ty a) LinearMap.id w 1 j) =
            fun w => 1 * w 1 j := by
          funext w
          simp [pairL_apply]
        rw [hw, jetN_coord, map_one, _root_.one_mul]
      · show MvPolynomial.constantCoeff (MvPolynomial.X ((1 : Fin 2), j) : MvPolynomial (Fin 2 × Fin g) ℂ) = 0
        simp
  have hσB : ∀ p : Fin 2 × Fin g, (jetSubstP m (fun p => ![fun j => MvPolynomial.X ((0 : Fin 2), j),
      fun j => psIn g m ![1] ((anFB ty).A.act (H.bar a) j)] p.1 p.2) :
        Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
      (psJet m (MvPowerSeries.X p)) = jetN m (fun w => pairL LinearMap.id (tyAct ty (H.bar a)) w p.1 p.2) := by
    rintro ⟨i, j⟩
    fin_cases i
    · show (jetSubstP m _ : Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
        (psJet m (MvPowerSeries.X ((0 : Fin 2), j))) =
          jetN m (fun w => pairL LinearMap.id (tyAct ty (H.bar a)) w 0 j)
      rw [subst_X_eq]
      · show Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 2), j)) = _
        have hw : (fun w : Fin 2 → Fin g → ℂ => pairL LinearMap.id (tyAct ty (H.bar a)) w 0 j) =
            fun w => 1 * w 0 j := by
          funext w
          simp [pairL_apply]
        rw [hw, jetN_coord, map_one, _root_.one_mul]
      · show MvPolynomial.constantCoeff (MvPolynomial.X ((0 : Fin 2), j) : MvPolynomial (Fin 2 × Fin g) ℂ) = 0
        simp
    · show (jetSubstP m _ : Jet ℂ (Fin 2 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m)
        (psJet m (MvPowerSeries.X ((1 : Fin 2), j))) =
          jetN m (fun w => pairL LinearMap.id (tyAct ty (H.bar a)) w 1 j)
      rw [subst_X_eq]
      · show Ideal.Quotient.mk _ (psIn g m ![1] ((anFB ty).A.act (H.bar a) j)) = _
        have hw : (fun w : Fin 2 → Fin g → ℂ => pairL LinearMap.id (tyAct ty (H.bar a)) w 1 j) =
            fun w => ty j ((H.bar a : 𝓞 E) : E) * w 1 j := by
          funext w
          simp [pairL_apply, tyAct]
        rw [hw, jetN_coord, h3, mk_psIn_lin]
      · show MvPolynomial.constantCoeff (psIn g m ![1] ((anFB ty).A.act (H.bar a) j)) = 0
        rw [h3]
        unfold psIn psTrunc
        simp
        apply Finset.sum_eq_zero
        intro e _
        rw [MvPolynomial.constantCoeff_monomial]
        split_ifs with he
        · subst he
          simp
        · rfl
  have R2 := GlobalTheory.JetLinSub.jetRd_linSubst _ _ _ _ g Φ.toAnFr 2 2 m _ _ hσA _ _ _ _ _ (he m).2
  have R3 := GlobalTheory.JetLinSub.jetRd_linSubst _ _ _ _ g Φ.toAnFr 2 2 m _ _ hσB _ _ _ _ _ (he m).2
  have AdjoinForm := (GlobalTheory.AnVal.jetRd_mul_inv_pow _ _ _ _ g Φ.toAnFr 2 m _ _ _ _ _ _ _ _ _ _ R1 R2).1
  refine GlobalTheory.AnVal.JetCorr.corr_of_jetRd _ _ _ _ g Φ.toAnFr hImm 2 m _ _ _ _ _ _ _ _ _ _ AdjoinForm R3 ?_
  exact sameSum_cancel _ _ _ _ (fun k => jetMap_unique Φ.toAnFr (R1.1 (Sum.inl k)) (R3.1 k))
    (fun k => jetMap_unique Φ.toAnFr (R1.1 (Sum.inr k)) (R2.1 k))
end GlobalTheory.AnValAd
