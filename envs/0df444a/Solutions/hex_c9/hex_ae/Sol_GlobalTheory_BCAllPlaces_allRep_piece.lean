-- Prove2me | solution 1 for GlobalTheory.BCAllPlaces.allRep_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:29.419992+00:00
-- url     : https://prove2.me/submissions/d94f6e85-e9ce-4314-9f9e-fef59bb2211d

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_BCAllPlaces_AllRep_congr
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_BCAllPlaces_allw
import Theorems.hex_41.hex_db.Thm_GlobalTheory_BCAllPlaces_allTw
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a9.hex_2d.Thm_GlobalTheory_BCGal_AwayRep_congr
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_BCGal_eta_alg
import Theorems.hex_da.hex_ef.Thm_GlobalTheory_BCGal_param_int
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_18.hex_09.Thm_GlobalTheory_TwistLG_cont_twGL
import Theorems.hex_61.hex_de.Thm_GlobalTheory_TwistLG_isSSRep_twGL
import Theorems.hex_e7.hex_f9.Thm_GlobalTheory_TwistLG_param_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace GlobalTheory.BCAllPlaces
theorem _root_.solution (hLP : TieLP N A) (hAut : TieAut N A) (hGal : TieGal N A) (hG : exists_galois_rep_local_global_compatible N A)
    {a : ℕ} (ha : 1 ≤ a) (π : A.CG a) (hc : A.csd π) (m : ℤ)
    (hinf : ∀ τ, (A.infG π τ).Nodup ∧
      ∀ z ∈ A.infG π τ, ∃ n : ℤ, z + (((m : ℝ) / 2 : ℝ) : ℂ) = (n : ℂ) + ((a : ℂ) - 1) / 2) :
    AllRep N A i a fun w => A.lpTw (A.locG π w) ((m : ℝ) / 2 + (1 - (a : ℝ)) / 2) := by
  rcases Int.even_or_odd' m with ⟨k, hk | hk⟩ <;> subst hk
  ·
    have hralg : A.ralg π := (A.ralg_def π).2 fun τ => ⟨(hinf τ).1, fun z hz => by
      obtain ⟨n, hn⟩ := (hinf τ).2 z hz
      exact ⟨n - k, by push_cast at hn ⊢; linear_combination hn⟩⟩
    obtain ⟨ρ1, c1, ss1, away1, over1⟩ := (hG i).1 a ha π hc hralg
    obtain ⟨χA, cA, awayA, overA⟩ := (hG i).2.2 A.etaT (1 / 2) fun τ z hz => by
      obtain ⟨n, hn⟩ := (eta_alg N A hAut 0 τ).1 z hz
      exact ⟨n, by push_cast at hn ⊢; linear_combination hn⟩
    obtain ⟨χB, cB, awayB, overB⟩ := (hG i).2.2 A.etaTinv ((k : ℝ) - 1 / 2) fun τ z hz => by
      obtain ⟨n, hn⟩ := (eta_alg N A hAut (k - 1) τ).2 z hz
      exact ⟨n, by push_cast at hn ⊢; linear_combination hn⟩
    have f1 := allw N A i ρ1 _ (fun w hw => (away1 w hw).1) fun w hw => ⟨(over1 w hw).1, (over1 w hw).2.2⟩
    have fA := allw N A i χA _ awayA fun w hw => ⟨(overA w hw).1, (overA w hw).2.1⟩
    have fB := allw N A i χB _ awayB fun w hw => ⟨(overB w hw).1, (overB w hw).2.1⟩
    let ρ2 := twGL ρ1 (Matrix.GeneralLinearGroup.det.comp χA)
    have c2 : ContQ N i ρ2 := cont_twGL ρ1 χA c1 cA
    have f2 := allTw N A i hGal ρ1 χA c1 cA f1 fA
    have f3 := allTw N A i hGal ρ2 χB c2 cB f2 fB
    refine ⟨twGL ρ2 (Matrix.GeneralLinearGroup.det.comp χB), cont_twGL ρ2 χB c2 cB,
      isSSRep_twGL _ _ (isSSRep_twGL _ _ ss1), fun w => ⟨(f3 w).1, ?_⟩⟩
    rw [(f3 w).2, param_int N A hLP]
    congr 1
    push_cast
    ring
  ·
    have hcsd : A.csd (A.tw π A.etaT) := A.csd_tw π A.etaT hAut.1.1 hc
    have hralg : A.ralg (A.tw π A.etaT) := (A.ralg_def _).2 fun τ => by
      obtain ⟨e, he⟩ := Multiset.card_eq_one.mp (A.infG_card A.etaT τ)
      rw [A.infG_tw π A.etaT τ e he]
      refine ⟨(hinf τ).1.map (add_left_injective e), fun y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      obtain ⟨n, hn⟩ := (hinf τ).2 z hz
      obtain ⟨j, hj⟩ := (eta_alg N A hAut 0 τ).1 e (by rw [he]; exact Multiset.mem_singleton_self e)
      exact ⟨n + j - k - 1, by push_cast at hn hj ⊢; linear_combination hn + hj⟩
    obtain ⟨ρ1, c1, ss1, away1, over1⟩ := (hG i).1 a ha _ hcsd hralg
    obtain ⟨χ1, cχ, awayχ, overχ⟩ := (hG i).2.2 A.etaTinv ((k : ℝ) + 1 / 2) (eta_alg N A hAut k · |>.2)
    have f1 := allw N A i ρ1 _ (fun w hw => (away1 w hw).1) fun w hw => ⟨(over1 w hw).1, (over1 w hw).2.2⟩
    have fχ := allw N A i χ1 _ awayχ fun w hw => ⟨(overχ w hw).1, (overχ w hw).2.1⟩
    have f2 := allTw N A i hGal ρ1 χ1 c1 cχ f1 fχ
    refine ⟨twGL ρ1 (Matrix.GeneralLinearGroup.det.comp χ1), cont_twGL ρ1 χ1 c1 cχ, isSSRep_twGL _ _ ss1,
      fun w => ⟨(f2 w).1, ?_⟩⟩
    rw [(f2 w).2, param_twist N A hLP]
    congr 1
    push_cast
    ring
end GlobalTheory.BCAllPlaces
