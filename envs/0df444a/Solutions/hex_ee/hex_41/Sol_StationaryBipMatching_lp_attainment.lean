-- Prove2me | solution 1 for StationaryBipMatching.lp_attainment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:51.502746+00:00
-- url     : https://prove2.me/submissions/76e89cc2-745e-4d10-8f96-a1327cccc4f6

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open StationaryBipMatching Set Finset

theorem solution {m k : ℕ} (M : Market m k) :
    (∃ x, M.IsTLPoffOptimal x) ∧ (∃ x, M.IsTLPonOptimal x) := by
  classical
  let dec (v : ((Fin m → Fin k → ℝ) × (Fin m → ℝ))) : LPSol m k := ⟨v.1,v.2⟩
  let F : Set ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) := {v | M.offFeasible (dec v)}
  let G : Set ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) := {v | M.onFeasible (dec v)}
  have hF : IsClosed F := by
    change IsClosed {v : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) | (∀ i, v.2 i + ∑ j, v.1 i j = M.offRate i) ∧
      (∀ j (H : Finset (Fin m)), ∑ i ∈ H, v.1 i j ≤ M.onRate j *
        (1-Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))) ∧
      (∀ i j, 0 ≤ v.1 i j) ∧ ∀ i, 0 ≤ v.2 i}
    simp only [ofPred_and,ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun j => isClosed_iInter fun H => isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))))
  have hG : IsClosed G := by
    change IsClosed (F ∩ {v : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) | ∀ i j, v.1 i j / M.onRate j ≤ v.2 i / M.patience i})
    simp only [ofPred_forall]
    exact hF.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop))
  let z : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) := (0,M.offRate)
  have hz : z ∈ G := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · simp [dec,z]
    · intro j H
      simp only [dec,z,Pi.zero_apply,sum_const_zero]
      apply mul_nonneg (M.onRate_pos j).le
      apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ =>
        div_nonneg (M.offRate_pos i).le (M.patience_pos i).le))
    · simp [dec,z]
    · exact fun i => (M.offRate_pos i).le
    · intro i j
      simpa [dec,z] using div_nonneg (M.offRate_pos i).le (M.patience_pos i).le
  let upper : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) := (fun i _ => M.offRate i,M.offRate)
  have hbox : F ⊆ Icc (0:((Fin m → Fin k → ℝ) × (Fin m → ℝ))) upper := by
    rintro v ⟨flow,_,edge,ab⟩
    refine ⟨⟨edge,ab⟩,⟨?_,?_⟩⟩
    · intro i j
      have h := single_le_sum (fun l _ => edge i l) (mem_univ j)
      have e := flow i
      have b := ab i
      change v.1 i j ≤ M.offRate i
      dsimp [dec] at *
      linarith
    · intro i
      have e := flow i
      have h := sum_nonneg (fun j (_ : j ∈ (univ : Finset (Fin k))) => edge i j)
      change v.2 i ≤ M.offRate i
      dsimp [dec] at *
      linarith
  have Fcomp : IsCompact F := isCompact_Icc.of_isClosed_subset hF hbox
  have Gsub : G ⊆ F := fun _ h => h.1
  have Gcomp : IsCompact G := Fcomp.of_isClosed_subset hG Gsub
  have obj : Continuous (fun v : ((Fin m → Fin k → ℝ) × (Fin m → ℝ)) => M.lpGain (dec v)) := by
    unfold Market.lpGain dec
    fun_prop
  obtain ⟨u,hu,maxu⟩ := Fcomp.exists_isMaxOn ⟨z,Gsub hz⟩ obj.continuousOn
  obtain ⟨v,hv,maxv⟩ := Gcomp.exists_isMaxOn ⟨z,hz⟩ obj.continuousOn
  exact ⟨⟨dec u,hu,fun y hy => maxu (show (y.edge,y.abandon) ∈ F from hy)⟩,
    ⟨dec v,hv,fun y hy => maxv (show (y.edge,y.abandon) ∈ G from hy)⟩⟩
