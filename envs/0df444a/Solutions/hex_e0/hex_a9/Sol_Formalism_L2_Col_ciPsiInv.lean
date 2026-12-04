-- Prove2me | solution 1 for Formalism.L2.Col.ciPsiInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:40.605064+00:00
-- url     : https://prove2.me/submissions/637f35df-c50c-4d9b-b59e-9ef0d582f24a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_c5.hex_c9.Thm_Formalism_L2_Col_ciPhiG_congr
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_2e.hex_2b.Thm_Formalism_L2_Col_ciEntB_join0
import Theorems.hex_23.hex_50.Thm_Formalism_L2_Col_ciPsiAt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (al : (ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).β 0)
    (P : rowSG Pr sel (mu0 X.F X.E X.K S)) (x₀ : HomE X.E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1))) (y' z : Sp X.E (Examples₂.R0.N (0 + 1)))
    (hz : ∀ i, IntAt P.1 (((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 0 else (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq).M))⁻¹ * z i)) :
    PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P
        ((ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).h 0 al P) x₀ (y' + z) =
      PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P
        ((ciIdx Ch (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K))).h 0 al P) x₀ y' := by
  have hG := ciMemG sel S P
  have hu := ciQ_notMem_sq hX hPr hG
  obtain ⟨cK, hcK⟩ := ciPsiAt_eq Ch sel S P
  show PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 x₀ (y' + z) =
    PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 x₀ y'
  rw [hcK, hcK]
  congr 1
  refine ciPhiG_congr (ciQ_mem P.1) (ciQ_ne_zero hu) _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) fun p p' hp hp' => ?_
  have hc1 : cOf Examples₂.R0 (0 + 1) = 0 := rfl
  have hN1 : Examples₂.R0.N (0 + 1) = 24 := rfl
  have hN0 : Examples₂.R0.N 0 = 8 := rfl
  have ha : Examples₂.R0.r + (0 + 1 - 1) * Examples₂.R0.t = 9 := rfl
  have hp24 : p < Examples₂.R0.N (0 + 1) := by omega
  have hp8 : p' ≤ Examples₂.R0.N 0 := by omega
  rw [ciEntB_join0 _ x₀ (y' + z) hp24 hp8, ciEntB_join0 _ x₀ y' hp24 hp8]
  by_cases h8 : p' < Examples₂.R0.N 0
  · rw [dif_pos h8, dif_pos h8]
    exact ⟨0, ciIntAt_zero, by rw [mul_zero, add_zero]⟩
  · rw [dif_neg h8, dif_neg h8]
    have h1 := hz ⟨p, hp24⟩
    rw [if_pos hG, pow_zero, inv_one, one_mul] at h1
    exact ⟨z ⟨p, hp24⟩, h1, by rw [Pi.add_apply, mul_add]⟩
end Formalism.L2.Col
