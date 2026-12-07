-- Prove2me | solution 1 for GlobalTheory.LvT.Built.KMap.map_muAtT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:45.712832+00:00
-- url     : https://prove2.me/submissions/e35b03e4-ff02-4be3-ac10-ac25a45a9084

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_0d.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRecordDat
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValues
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntAtOfLocTop
import Definitions.hex_83.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdSubEqOrdDet
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TildeQDetPtEqChiId
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Theorems.hex_8c.hex_ba.Thm_GlobalTheory_LvT_Built_KMap_sel_mem_QE
import Theorems.hex_4e.hex_4b.Thm_GlobalTheory_LvT_Built_KMap_locK_eq_val
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_09.hex_13.Thm_GlobalTheory_CharVal_natCast_notMem_of_ne
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_ColPeriod_levelPrimes
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_ColPeriod_natCast_notMem_of_ne
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d1.hex_09.Thm_GlobalTheory_LocCharComp_locChar_eq_locK
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_Mem_Chr_CharModel_locK_unr
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a4.hex_1c.Thm_GlobalTheory_Mem_ReadTwist_plc_under_eq_iff
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_NormOneUnit_mem_QE
import Theorems.hex_f0.hex_33.Thm_GlobalTheory_NormOneUnit_mem_vGs
import Theorems.hex_fe.hex_11.Thm_GlobalTheory_NormOneUnit_resChar_eq
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_50.hex_3e.Thm_GlobalTheory_T_tame_character_values_eq_heckeChar_local_values
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.KMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open Formalism.L2.Forms (fnOf shiftOf)
open Formalism.L2.Host (HChar)
open GlobalTheory.GO.ChSrc (trueWt nuEnd sS sD polFn fnPol)
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (InBox)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {σ : X.K →+* ℂ} {e : Fin R.m → X.Tau → ℚ} {m0 : Fin R.m → HChar X.E} {eta ξ : HChar X.E}
namespace GlobalTheory.LvT.Built.KMap
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hg : ∀ k, Pr.g k ∈ S) (ht : Ch.Tied σ e m0 eta)
    (hG : MuqTieG (R := R) sel mu cst σ m0) (h : Reads σ (mu : Chr X.F X.E X.K) ξ) (j : Fin R.m) (P : rowSG Pr sel mu) (a : X.Eˣ) :
    σ (muAtT Ch sel mu cst j.1 P (a : X.E)) = (((m0 j * ξ).locK P.1 a : ℂˣ) : ℂ)⁻¹ := by
  classical
  have hlp := GlobalTheory.ColPeriod.levelPrimes X Pr sel S mu hX hPr hsel P
  have hta := GlobalTheory.Mem.ReadTwist.tameAt h fun v => Subgroup.mem_iInf.1 mu.2.1.2 v
  have hq := (GlobalTheory.T.tame_character_values_eq_heckeChar_local_values X.F X.E X.K σ _ ξ h hta P.1).2 hlp.1.2
  have hm : ∀ x, (((m0 j * ξ)⁻¹.locK P.1 x : ℂˣ) : ℂ) = (((m0 j).locK P.1 x : ℂˣ) : ℂ)⁻¹ * ((ξ.locK P.1 x : ℂˣ) : ℂ)⁻¹ := fun x => by
    rw [← mul_inv, ← Units.val_mul, ← Units.val_inv_eq_inv_val]
    rfl
  have hu : ∀ (x : X.Eˣ) (y : 𝓞 X.E) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ), (x : X.E) = (y : X.E) →
      (c : 𝓞 X.E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal y → P.1.valuation X.E (x : X.E) = 1 := fun x y c hx hc => by
    rw [hx]
    exact GlobalTheory.NormOneUnit.val_eq_one fun hy => c.ne_zero (hc.trans (Ideal.Quotient.eq_zero_iff_mem.2 hy))
  rw [← Units.val_inv_eq_inv_val]
  refine GlobalTheory.LocCharComp.locChar_eq_locK X.E X.K σ P.1 (m0 j * ξ)⁻¹ _ _ hlp.1.2 (fun q hq' => ?_) (fun x y c hx hc => ?_) a
  · rw [hm, ← hq q hq']
    by_cases hP : P.1 ∈ Pr.vGs
    · rw [if_pos hP, hG j.1 j.2 P hP q hq', Units.val_inv_eq_inv_val, map_inv₀]
    · have hg' : ∀ k, ((Pr.g k : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal := fun k =>
        GlobalTheory.ColPeriod.natCast_notMem_of_ne (hPr.g_prime k) hlp.1.1 (fun h => hlp.2 hP (h ▸ hg k)) P.1 (Ideal.absNorm_mem _)
      rw [if_neg hP, muqT, dif_pos j.2, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_inv₀,
        ht.muVal j P.1 hg', ← locK_eq_val (m0 j) P.1 ((ht.mu0 j).unr _ hg') q
          (hq' ▸ GlobalTheory.CharVal.val_natCast_of_notMem_sq (Ideal.absNorm_mem _) hlp.1.2)]
  · rw [hm]
    by_cases hP : P.1 ∈ Pr.vGs
    · have hun : ξ.UnrAt P.1 := by
        by_contra hn
        obtain ⟨k, hk⟩ := GlobalTheory.NormOneUnit.mem_vGs hP
        have gk : ((Pr.g k : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := hPr.piG_norm k ▸ P.1.asIdeal.mul_mem_left _ hk
        have h1 := (GlobalTheory.NormOneUnit.mem_QE mu hsel (sel_mem_QE (sel := sel) h hn)).2.2.2
        rw [show (sel (P.1.under (𝓞 X.F))).under (𝓞 X.F) = P.1.under (𝓞 X.F) from HeightOneSpectrum.ext (hsel _),
          (GlobalTheory.Mem.ReadTwist.plc_under_eq_iff (F := X.F) P.1 (hPr.g_prime k)).2 gk] at h1
        exact h1 (hg k)
      rw [if_pos hP, GlobalTheory.NormOneUnit.locK_unr hun (hu x y c hx hc), (ht.mu0 j).atg ⟨P.1, hP⟩ x y c hx hc, chiP, dif_pos hP, chiAt, extChi,
        dif_pos j.2, Units.val_inv_eq_inv_val, map_inv₀, inv_inv, Units.val_one, inv_one, mul_one]
    · have hg' : ∀ k, ((Pr.g k : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal := fun k =>
        GlobalTheory.ColPeriod.natCast_notMem_of_ne (hPr.g_prime k) hlp.1.1 (fun h => hlp.2 hP (h ▸ hg k)) P.1 (Ideal.absNorm_mem _)
      rw [if_neg hP, GlobalTheory.NormOneUnit.locK_unr ((ht.mu0 j).unr _ hg') (hu x y c hx hc), MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
        map_inv₀, GlobalTheory.NormOneUnit.resChar_eq h hta P.1 c y x hx hc.symm, Units.val_one, inv_one, one_mul]
end GlobalTheory.LvT.Built.KMap
