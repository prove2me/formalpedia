-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.deg_uB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:54:18.403849+00:00
-- url     : https://prove2.me/submissions/a7888d16-6610-45a6-8e7e-dfef0779456a

import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Theorems.hex_c3.hex_16.Thm_Formalism_FourierDecayAlt_P_PBD_isLocPt_toStd_iff
import Theorems.hex_2a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBFV_waveG_nice
import Theorems.hex_1d.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_zero
import Theorems.hex_2f.hex_25.Thm_Formalism_FourierDecayAlt_P_PBL_form_smul_l
import Theorems.hex_50.hex_73.Thm_Formalism_FourierDecayAlt_P_PBL_form_smul_r
import Theorems.hex_0b.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBL_form_zero_l
import Theorems.hex_fc.hex_44.Thm_Formalism_FourierDecayAlt_P_PBL_form_zero_r
import Theorems.hex_28.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_g_pos_of_built
import Theorems.hex_e2.hex_2b.Thm_Formalism_FourierDecayAlt_P_PBL_nv_pair
import Theorems.hex_2a.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBL_nv_smul
import Theorems.hex_6f.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBL_onOld_id
import Theorems.hex_d7.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBL_pj_smul
import Theorems.hex_ce.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBL_pj_zero_l
import Theorems.hex_21.hex_74.Thm_Formalism_FourierDecayAlt_P_PBL_pj_zero_r
import Theorems.hex_12.hex_50.Thm_Formalism_FourierDecayAlt_P_PBL_slv_nv
import Theorems.hex_38.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBL_uB_neg
import Theorems.hex_6e.hex_63.Thm_Formalism_FourierDecayAlt_P_PBL_uB_nv
import Theorems.hex_03.hex_26.Thm_Formalism_FourierDecayAlt_P_PBL_uB_pos
import Theorems.hex_07.hex_4f.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_waveG_smul__940720813678

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
theorem solution (hDW : KB.DegWave) (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀)
    (F : ∀ v : Fin S.f, ℝ → B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))
    (hF : ∀ v ε, 0 < ε → KB.CptCoef (p v).T.base (F v ε)) (v : Fin S.f) (ε : ℝ) (hε : 0 < ε) (j : ℕ)
    (hj : j ≤ S.G.r) (a : List C.Letter) (K : ℕ) (grid : Fin K → Fin (2 * j + 1) → ℝ)
    (hinj : ∀ b, Function.Injective (grid b)) (s : ℂ) (h h' : C.LPt) :
    s ^ K * (p v).form j hj a (KB.waveG ((p v).T.bs j) s a (uB S p F v ε j hj a h)) (uB S p F v ε j hj a h') =
      ∑ n : Fin K → Fin (2 * j + 1), ((∏ b, F7.lagCo (grid b) (n b) : ℝ) : ℂ) *
        KB.pairJ ((p v).form j hj a) (List.ofFn fun b => grid b (n b))
          (KB.waveG ((p v).T.bs j) s _ (uB S p F v ε j hj (KB.plusW (List.ofFn fun b => grid b (n b)) a) h))
          (uB S p F v ε j hj (KB.minusW (List.ofFn fun b => grid b (n b)) a) h') := by
  have hgpos := g_pos_of_built hB
  by_cases hloc : D.IsLocPt h j ∧ D.IsLocPt h' j
  · obtain ⟨hh, hh'⟩ := hloc
    have hH : D.IsLocPt (stdS S h) j := (PBD.isLocPt_toStd_iff _ _ hgpos h 1 j).2 hh
    have hH' : D.IsLocPt (stdS S h') j := (PBD.isLocPt_toStd_iff _ _ hgpos h' 1 j).2 hh'
    have hdeg := hDW (Wp (S.pl v)) (Wq (S.pl v)) (D.parOf S v) (p v) (F v ε) j hj a (stdS S h) (stdS S h') hH hH' K
      grid s LinearMap.id (fun ε x hx => hx) (hF v ε hε) hinj
    simp only [LinearMap.id_apply, onOld_id] at hdeg
    set Dh : ℂ := (((√(nnS S h) / bS S h : ℝ) : ℂ)) with hDh
    set Dh' : ℂ := (((√(nnS S h') / bS S h' : ℝ) : ℂ)) with hDh'
    rw [uB_pos S p F v ε j hj a h hh, uB_pos S p F v ε j hj a h' hh', waveG_smul']
    obtain ⟨ε2, hε2, hs, hs'⟩ := nv_pair (slv_nv (p v) (hF v ε hε) j hj a (stdS S h) hH)
      (slv_nv (p v) (hF v ε hε) j hj a (stdS S h') hH')
    have hws := PBFV.waveG_nice ((p v).T.bs j) ε2 s a _ hs
    rw [form_smul_l (p v) j hj a _ _ _ hws (nv_smul _ hs'), form_smul_r (p v) j hj a _ _ _ hws hs']
    have hL : s ^ K * (Dh * (conj Dh' * (p v).form j hj a (KB.waveG ((p v).T.bs j) s a
        (KB.slv (p v).T (F v ε) j hj a (stdS S h) ((stdS_size S h).trans hh.2)))
        (KB.slv (p v).T (F v ε) j hj a (stdS S h') ((stdS_size S h').trans hh'.2)))) =
        Dh * conj Dh' * (s ^ K * (p v).form j hj a (KB.waveG ((p v).T.bs j) s a
        (KB.slv (p v).T (F v ε) j hj a (stdS S h) hH.2)) (KB.slv (p v).T (F v ε) j hj a (stdS S h') hH'.2)) := by
      ring
    rw [hL, hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    set ys := List.ofFn fun b => grid b (n b) with hys
    obtain ⟨ε3, hε3, hp, hm⟩ := nv_pair (slv_nv (p v) (hF v ε hε) j hj (KB.plusW ys a) (stdS S h) hH)
      (slv_nv (p v) (hF v ε hε) j hj (KB.minusW ys a) (stdS S h') hH')
    have hwp := PBFV.waveG_nice ((p v).T.bs j) ε3 s _ _ hp
    rw [uB_pos S p F v ε j hj (KB.plusW ys a) h hh, uB_pos S p F v ε j hj (KB.minusW ys a) h' hh', waveG_smul',
      pj_smul (p v) j hj a ys _ _ _ _ hwp hm]
    ring
  · have h0 : uB S p F v ε j hj a h = 0 ∨ uB S p F v ε j hj a h' = 0 := by
      by_cases hh : D.IsLocPt h j
      · exact Or.inr (uB_neg S p F v ε j hj a h' fun hh' => hloc ⟨hh, hh'⟩)
      · exact Or.inl (uB_neg S p F v ε j hj a h hh)
    obtain ⟨ε1, hε1, hx, hx'⟩ := nv_pair (uB_nv hB F hF v ε hε j hj a h) (uB_nv hB F hF v ε hε j hj a h')
    have hwx := PBFV.waveG_nice ((p v).T.bs j) ε1 s a _ hx
    have lhs0 : (p v).form j hj a (KB.waveG ((p v).T.bs j) s a (uB S p F v ε j hj a h)) (uB S p F v ε j hj a h') = 0 := by
      rcases h0 with h0 | h0
      · rw [h0, PBG.waveG_zero, form_zero_l (p v) j hj a _ hx']
      · rw [h0, form_zero_r (p v) j hj a _ hwx]
    rw [lhs0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun n _ => ?_
    set ys := List.ofFn fun b => grid b (n b) with hys
    obtain ⟨ε3, hε3, hp, hm⟩ := nv_pair (uB_nv hB F hF v ε hε j hj (KB.plusW ys a) h)
      (uB_nv hB F hF v ε hε j hj (KB.minusW ys a) h')
    have hwp := PBFV.waveG_nice ((p v).T.bs j) ε3 s _ _ hp
    by_cases hh : D.IsLocPt h j
    · rw [uB_neg S p F v ε j hj (KB.minusW ys a) h' fun hh' => hloc ⟨hh, hh'⟩, pj_zero_r (p v) j hj a ys _ hwp, mul_zero]
    · rw [uB_neg S p F v ε j hj (KB.plusW ys a) h hh, PBG.waveG_zero, pj_zero_l (p v) j hj a ys _ hm, mul_zero]
