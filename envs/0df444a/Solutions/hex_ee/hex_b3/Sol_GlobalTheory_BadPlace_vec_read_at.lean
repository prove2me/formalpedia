-- Prove2me | solution 1 for GlobalTheory.BadPlace.vec_read_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:41:23.218818+00:00
-- url     : https://prove2.me/submissions/998c4a55-b16f-462b-b29f-ec81ca66b41b

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_09.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaPairingInvariant
import Definitions.hex_82.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatP
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevel
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftVectorSchroedingerImageAtLevelPrime
import Theorems.hex_55.hex_8c.Thm_GlobalTheory_AdTh_RecPair_coe_eq_of_frame
import Theorems.hex_9c.hex_7d.Thm_GlobalTheory_AdTh_RecPair_selfDual_of_coe
import Theorems.hex_b7.hex_e4.Thm_GlobalTheory_Hk3_SplitMatch_idem_unique
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_3e.hex_96.Thm_GlobalTheory_PlaceModelSum_eq_or_mul_eq_zero
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_PlaceModelSum_mul_sum_orth
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_PlaceVec_frMapAdj_down
import Theorems.hex_c9.hex_f5.Thm_GlobalTheory_PlaceVec_frMapAdj_up
import Theorems.hex_c7.hex_b2.Thm_GlobalTheory_PlaceVec_isSBHalf_of_red
import Theorems.hex_d7.hex_f6.Thm_GlobalTheory_PlaceVec_omegaK_congr
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_PlaceVec_omegaQ_congr
import Theorems.hex_8d.hex_07.Thm_GlobalTheory_SplitLinear_isSBHalf_actO
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_SplitLinear_law_orth
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_c5.hex_b7.Thm_GlobalTheory_SplitOnto_cA_cA
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.BadPlace
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BadPlace
set_option maxHeartbeats 2000000
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ (i : Fin D.R.m) (t : T) (P : Pl D.host.E), P ∈ R.Pg ∨ P ∈ R.Q t → ∀ e f, IsPrimeIdem P e f → ∀ k, SuppF (Wc D i) f k → ∃ (ea : AE D) (Tm : (WO (Vc D i) (Wc D i) → ℂ) →ₗ[ℂ] (WO (Vc D i) (Wc D i) → ℂ)) (c : ℂ), IsIdemSum ea (R.Pg ∪ R.Q t) ∧ IsSplitIdem D e ∧ e * ea = e ∧ f = e + cA D e ∧ IsStdChar D R.ψ (-1) ∧ IsSelfDualC (Vc D i) (R.ΛV i) ∧ IsSelfDualC (Wc D i) (R.ΛW i) ∧ IsThetaFunO R.ψ (Vc D i) (Wc D i) (R.vacP i) ∧ IsLatVac (heisO R.ψ (Vc D i) (Wc D i)) (latO (Vc D i) (Wc D i) (R.ΛV i : Set (Fin (Vc D i).rank → D.host.E)) (R.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) fun _ => True) (R.vacP i) ∧ IsPlaceModel R.ψ (symplO (Vc D i) (Wc D i)) (heisO R.ψ (Vc D i) (Wc D i)) (cA D ea) (latO (Vc D i) (Wc D i) (R.ΛV i : Set (Fin (Vc D i).rank → D.host.E)) (R.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) fun _ => True) 1 (R.vacP i) Tm ∧ IsSBHalf (cA D ea) (latO (Vc D i) (Wc D i) (R.ΛV i : Set (Fin (Vc D i).rank → D.host.E)) (R.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) fun _ => True) (datP R i t ea) ∧ IsSBHalf (cA D ea) (latO (Vc D i) (Wc D i) (R.ΛV i : Set (Fin (Vc D i).rank → D.host.E)) (R.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) fun _ => True) (fun x => datP R i t ea (actO (Vc D i) (Wc D i) 1 k⁻¹ x)) ∧ R.vP i t = Tm (datP R i t ea) ∧ R.ωP i t (1, k) (R.vP i t) = c • Tm (fun x => datP R i t ea (actO (Vc D i) (Wc D i) 1 k⁻¹ x)) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hL hF i t P hP e f hPI k hk
  obtain ⟨⟨hψ, hvac⟩, ea, hIS, hth⟩ := hL.thP.vP i t
  obtain ⟨⟨Tm, hTm⟩, hall⟩ := hth
  have hvP : R.vP i t = Tm (datP R i t ea) := hall Tm hTm
  have lV := GlobalTheory.AdTh.RecPair.coe_eq_of_frame (hL.lev.βV i)
  have lW := GlobalTheory.AdTh.RecPair.coe_eq_of_frame (hL.lev.βW i)
  have hSV : IsSelfDualC (Vc D i) (R.ΛV i) := GlobalTheory.AdTh.RecPair.selfDual_of_coe lV
  have hSW : IsSelfDualC (Wc D i) (R.ΛW i) := GlobalTheory.AdTh.RecPair.selfDual_of_coe lW
  have hIS' := hIS
  obtain ⟨⟨es, hes, hsum⟩, hc⟩ := hIS'
  have hPm : P ∈ R.Pg ∪ R.Q t := Finset.mem_union.2 hP
  obtain ⟨rfl, rfl⟩ := GlobalTheory.Hk3.SplitMatch.idem_unique (hes P hPm) hPI
  have h1 : ∀ PP ∈ R.Pg ∪ R.Q t, IsSplitIdem D (es PP) := fun PP hPP => (hes PP hPP).1
  have h2 : ∀ PP ∈ R.Pg ∪ R.Q t, ∀ QQ ∈ R.Pg ∪ R.Q t, QQ ≠ PP → es PP * es QQ = 0 := by
    intro PP hPP QQ hQQ hne
    refine (GlobalTheory.PlaceModelSum.eq_or_mul_eq_zero (h1 PP hPP) (h1 QQ hQQ)).resolve_left fun h => hne ?_
    refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
    by_cases hx : x = 0
    · rw [hx]; exact iff_of_true (zero_mem _) (zero_mem _)
    · rw [(hes PP hPP).2 x hx, (hes QQ hQQ).2 x hx, h]
  have hee : es P * ea = es P := by
    rw [hsum]; exact GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hPm
  have ho := (GlobalTheory.PlaceModelSum.isOrthSum_of_isIdemSum hIS).conj
  have hinf : infPart D (cA D ea) = 0 := ho.infPart_eq
  have hSB : IsSBHalf (cA D ea) (latO (Vc D i) (Wc D i) (R.ΛV i : Set (Fin (Vc D i).rank → D.host.E))
      (R.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) fun _ => True) (datP R i t ea) :=
    GlobalTheory.PlaceVec.isSBHalf_of_red hSV.1 hSW.1 hinf (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i))
      (GlobalTheory.PlaceVec.frMapAdj_add _ _ _ _) (GlobalTheory.PlaceVec.frMapAdj_up _ _ _ _) (GlobalTheory.PlaceVec.frMapAdj_down _ _ _ _)
      (R.Pg ∪ R.Q t) (fun y => omegaK R.Pg y * omegaQ (R.Q t) (Wc D i).rank (R.xiR t) (-1) y) fun y y' h => by
        rw [GlobalTheory.PlaceVec.omegaK_congr R.Pg fun PP hPP => h PP (Finset.mem_union_left _ hPP),
          GlobalTheory.PlaceVec.omegaQ_congr (R.Q t) _ (R.xiR t) _ fun PP hPP => h PP (Finset.mem_union_right _ hPP)]
  have hSB2 := GlobalTheory.SplitLinear.isSBHalf_actO hSV.1 hSW.1 1 k⁻¹ hSB
  have hcc : cA D ea * cA D (cA D ea) = 0 := by rw [GlobalTheory.SplitOnto.cA_cA, mul_comm, hc]
  have ha : cA D ea * cA D ea = cA D ea := ho.idem
  have r1 : cA D ea * cA D (es P) = cA D (es P) := by rw [← map_mul, mul_comm, hee]
  have r2 : ea * cA D (es P) = 0 := by
    have e1 : cA D (es P) = cA D (es P) * cA D ea := by rw [← map_mul, hee]
    rw [e1, ← mul_assoc, mul_comm ea, mul_assoc, hc, mul_zero]
  have r3 : cA D ea * es P = 0 := by
    have := congrArg (cA D) r2
    rwa [map_mul, GlobalTheory.SplitOnto.cA_cA, map_zero] at this
  have r4 : ea * es P = es P := by rw [mul_comm, hee]
  have key : (cA D ea + cA D (cA D ea)) * (es P + cA D (es P)) = es P + cA D (es P) := by
    rw [GlobalTheory.SplitOnto.cA_cA]
    linear_combination r1 + r2 + r3 + r4
  have hsupp : SuppAt (cA D ea) (Wc D i) k := fun a b => by
    rw [← hk a b, ← mul_assoc, key]
  have hLaw := GlobalTheory.SplitLinear.law_orth (hF i t).datum hSV hSW ho hcc hvac.theta hvac.lat one_ne_zero hTm
    (GlobalTheory.SplitLinear.suppAt_one _ _) hsupp (GlobalTheory.VecInv.isDetAt_detAt _ ha _ 1) (GlobalTheory.VecInv.isDetAt_detAt _ ha _ k)
  have hω := hLaw _ hSB
  rw [← hvP] at hω
  simp only [inv_one] at hω
  exact ⟨ea, Tm, _, hIS, (hes P hPm).1, hee, rfl, hψ, hSV, hSW, hvac.theta, hvac.lat, hTm, hSB, hSB2, hvP, hω⟩
