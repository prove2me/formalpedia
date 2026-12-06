-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.iter_levels
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:20:55.875291+00:00
-- url     : https://prove2.me/submissions/652fdb88-5908-40d2-9246-9a889b2dee0a

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Theorems.hex_a7.hex_27.Thm_Formalism_FourierDecayAlt_P_CutBP_EE_top_nonneg
import Theorems.hex_46.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutBP_ae_all_ne_zero
import Theorems.hex_a1.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutBP_fibre_step
import Theorems.hex_f2.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBL_ae_ne_zero_complex
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (hA : P5.ThmPActual) (p : KB.Pl P Wp Wq) (X : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (w : List C.Letter) (Cb : ℝ) (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hX : KB.CptCoef p.T.base X)
    (hw : TBB.AdmW P p.l0 Y w) (hmeas : AEStronglyMeasurable (topD p X w) volume) :
    ∀ m j : ℕ, j + m = P.r + 1 →
      (∀ c : Fin j → ℂ, (∀ l, c l ≠ 0) → 0 ≤ EE p X w j c) ∧
      AEMeasurable (fun c : Fin j → ℂ => ENNReal.ofReal (EE p X w j c)) ∧
      ∫⁻ c : Fin j → ℂ, ENNReal.ofReal (EE p X w j c) = ∫⁻ c, ENNReal.ofReal (topD p X w c) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = P.r + 1 := by omega
    exact ⟨fun c _ => EE_top_nonneg p X w c, hmeas.aemeasurable.ennreal_ofReal, rfl⟩
  | succ m ih =>
    intro j hj
    obtain ⟨hnn', hm', he'⟩ := ih (j + 1) (by omega)
    have hjr : j ≤ P.r := by omega
    let e : (Fin (j + 1) → ℂ) ≃ᵐ (Fin j → ℂ) × ℂ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) (Fin.last j)).trans MeasurableEquiv.prodComm
    have hmp : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_swap).comp (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℂ) (Fin.last j))
    have he : ∀ c, e c = ((fun i => c i.castSucc), c (Fin.last j)) := by
      intro c
      simp [e, MeasurableEquiv.piFinSuccAbove]
      rfl
    set g : (Fin j → ℂ) × ℂ → ENNReal :=
      fun q => ENNReal.ofReal (EE p X w (j + 1) (Fin.snoc (α := fun _ => ℂ) q.1 q.2)) with hg
    have hge : ∀ c, g (e c) = ENNReal.ofReal (EE p X w (j + 1) c) := by
      intro c
      rw [he c, hg]
      dsimp only
      congr 2
      exact Fin.snoc_init_self c
    have hgm : AEMeasurable g (volume.prod volume) := by
      have h1 : AEMeasurable (fun q => ENNReal.ofReal (EE p X w (j + 1) (e.symm q))) volume :=
        hm'.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
      refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only
      rw [← hge (e.symm q), e.apply_symm_apply]
    have hfib : ∀ c : Fin j → ℂ, (∀ l, c l ≠ 0) →
        0 ≤ EE p X w j c ∧ ENNReal.ofReal (EE p X w j c) = ∫⁻ t, g (c, t) := by
      intro c hc
      obtain ⟨hint, heq⟩ := fibre_step hA p X Y w Cb hCb hX hw j hjr c hc
      have hnnt : 0 ≤ᵐ[volume] fun t : ℂ => EE p X w (j + 1) (Fin.snoc (α := fun _ => ℂ) c t) := by
        filter_upwards [PBL.ae_ne_zero_complex] with t ht
        refine hnn' _ fun l => ?_
        induction l using Fin.lastCases with
        | last => simpa using ht
        | cast i => simpa using hc i
      refine ⟨heq ▸ integral_nonneg_of_ae hnnt, ?_⟩
      rw [heq, ofReal_integral_eq_lintegral_ofReal hint hnnt]
    have hae : (fun c : Fin j → ℂ => ENNReal.ofReal (EE p X w j c)) =ᵐ[volume] fun c => ∫⁻ t, g (c, t) := by
      filter_upwards [ae_all_ne_zero j] with c hc
      exact (hfib c hc).2
    refine ⟨fun c hc => (hfib c hc).1, ?_, ?_⟩
    · exact (hgm.lintegral_prod_right').congr hae.symm
    · rw [lintegral_congr_ae hae, ← lintegral_prod _ hgm, ← he']
      rw [show (volume.prod volume : Measure ((Fin j → ℂ) × ℂ)) = volume from rfl,
        ← hmp.lintegral_comp_emb e.measurableEmbedding]
      exact lintegral_congr fun c => hge c
