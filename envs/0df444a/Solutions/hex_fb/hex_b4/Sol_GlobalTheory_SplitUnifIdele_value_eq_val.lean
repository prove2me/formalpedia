-- Prove2me | solution 1 for GlobalTheory.SplitUnifIdele.value_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:21.658573+00:00
-- url     : https://prove2.me/submissions/f4984d23-f0f0-462c-a669-eef4f696559a

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_fa.hex_43.Thm_GlobalTheory_LFun_EulerTie_valuation_of_mem_notMem_sq
import Theorems.hex_af.hex_1a.Thm_GlobalTheory_LFun_UnrAt_locChar_eq_val
import Theorems.hex_6d.hex_16.Thm_GlobalTheory_LFun_compAt_incA
import Theorems.hex_7f.hex_f6.Thm_GlobalTheory_LFun_finPart_of_isPrimeIdem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_38.hex_a8.Thm_GlobalTheory_WeilAtPlace_compAt_cut
import Theorems.hex_ac.hex_18.Thm_GlobalTheory_WeilAtPlace_exists_eq_locIdele
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_WeilAtPlace_exists_isIdemAt_of_split
import Theorems.hex_e2.hex_18.Thm_GlobalTheory_WeilAtPlace_isPrimeIdem_infPart
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (hyp IsVacAt UnrPl)
noncomputable section
open GlobalTheory GlobalTheory.SplitUnifIdele
namespace GlobalTheory.SplitUnifIdele
theorem _root_.solution : ∀ (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) (w : HeightOneSpectrum (𝓞 D.host.E)), w.under (𝓞 D.host.F) = v → IsSplit (E := D.host.E) v → ∀ χ : (AE D)ˣ →* Circle, UnrAt χ w → ∃ (e : AE D) (ϖ : 𝓞 D.host.E) (x : (AE D)ˣ), Formalism.L2.NTheta.IsIdemAt e w ∧ ϖ ∈ w.asIdeal ∧ ϖ ∉ w.asIdeal ^ 2 ∧ (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e) ∧ ∀ χ' : (AE D)ˣ →* Circle, UnrAt χ' w → ((χ' x : Circle) : ℂ) = ((val (F := D.host.F) χ' w : ℂˣ) : ℂ) := by
  intro D v w hw hs χ _
  obtain ⟨e, he⟩ := GlobalTheory.WeilAtPlace.exists_isIdemAt_of_split hs hw
  have hP : IsPrimeIdem w e (e + cA D e) := Or.inl ⟨he, rfl⟩
  have hee : e * e = e := he.1.1
  have hlt : w.asIdeal ^ 2 < w.asIdeal ^ 1 :=
    Ideal.pow_right_strictAnti w.asIdeal w.ne_bot w.isPrime.ne_top (by norm_num : 1 < 2)
  rw [pow_one] at hlt
  obtain ⟨ϖ, h1, h2⟩ := SetLike.exists_of_lt hlt
  have hϖ0 : (ϖ : D.host.E) ≠ 0 := by
    intro h0
    exact h2 (by rw [show ϖ = 0 from RingOfIntegers.coe_eq_zero_iff.1 h0]; exact zero_mem _)
  have hab : incA D (ϖ : D.host.E) * incA D ((ϖ : D.host.E)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hϖ0, map_one]
  have hba : incA D ((ϖ : D.host.E)⁻¹) * incA D (ϖ : D.host.E) = 1 := by
    rw [mul_comm]; exact hab
  let x : (AE D)ˣ := ⟨e * incA D (ϖ : D.host.E) + (1 - e), e * incA D ((ϖ : D.host.E)⁻¹) + (1 - e),
    by linear_combination (incA D (ϖ : D.host.E) * incA D ((ϖ : D.host.E)⁻¹) - incA D (ϖ : D.host.E)
      - incA D ((ϖ : D.host.E)⁻¹) + 1) * hee + e * hab,
    by linear_combination (incA D ((ϖ : D.host.E)⁻¹) * incA D (ϖ : D.host.E) - incA D (ϖ : D.host.E)
      - incA D ((ϖ : D.host.E)⁻¹) + 1) * hee + e * hba⟩
  refine ⟨e, ϖ, x, he, h1, h2, rfl, fun χ' hχ' => ?_⟩
  obtain ⟨y, hy, hxy⟩ := GlobalTheory.WeilAtPlace.exists_eq_locIdele (GlobalTheory.WeilAtPlace.isPrimeIdem_infPart hP)
    (GlobalTheory.LFun.finPart_of_isPrimeIdem hP) x (by
      change e * (e * incA D (ϖ : D.host.E) + (1 - e) - 1) = e * incA D (ϖ : D.host.E) + (1 - e) - 1
      linear_combination (incA D (ϖ : D.host.E) - 1) * hee)
  have hy' : (y : w.adicCompletion D.host.E) = algebraMap D.host.E _ (ϖ : D.host.E) := by
    rw [hy, show (x : AE D) = e * incA D (ϖ : D.host.E) + (1 - e) from rfl,
      GlobalTheory.WeilAtPlace.compAt_cut (GlobalTheory.LFun.finPart_of_isPrimeIdem hP), GlobalTheory.LFun.compAt_incA]
  have hu : Formalism.L2.Host.IsUnifAt w y := by
    unfold Formalism.L2.Host.IsUnifAt
    rw [hy']
    exact (Formalism.UG.P.levelaf_valued_algebraMap _ _).trans
      (GlobalTheory.LFun.EulerTie.valuation_of_mem_notMem_sq w h1 h2)
  have := hχ'.locChar_eq_val hu
  rw [← this, hxy]
  rfl
end GlobalTheory.SplitUnifIdele
