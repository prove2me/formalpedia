-- Prove2me | solution 1 for Formalism.L2.Col.ciHe_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:23.70443+00:00
-- url     : https://prove2.me/submissions/1327eea0-6812-4b5f-8427-807f5c233672

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_Col_ciIntAt_q
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_2b.hex_15.Thm_Formalism_L2_Col_ciFPos
import Theorems.hex_07.hex_c7.Thm_Formalism_L2_Col_ciScE_lt
import Theorems.hex_02.hex_e9.Thm_Formalism_L2_Col_ciFine_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ n c a s : ℕ} {bl : List ℕ} (hfr : c = 0 ∨ k₀ = n) (A : Matrix (Fin n) (Fin n) E)
    (hAi : ∀ i j, IntAt P (A i j)) (hAt : A.BlockTriangular (fun i => fine a bl i.1)) (hs : s ≤ a ∨ n ≤ s) (l l' : Fin n) :
    IntAt P (A l l' * (q : E) ^ ((LocE.scE n (fun i => i + 1) l'.1 + if s ≤ LocE.fPos k₀ c n l'.1 then (1 : ℤ) else 0) -
      (LocE.scE n (fun i => i + 1) l.1 + if s ≤ LocE.fPos k₀ c n l.1 then (1 : ℤ) else 0))) := by
  rw [ciScE_lt _ l.2, ciScE_lt _ l'.2, ciFPos hfr (show l.1 < n + c by omega), ciFPos hfr (show l'.1 < n + c by omega), zero_add,
    zero_add]
  by_cases h1 : s ≤ l'.1 <;> by_cases h2 : s ≤ l.1
  · rw [if_pos h1, if_pos h2, sub_self, zpow_zero, mul_one]; exact hAi _ _
  · rw [if_pos h1, if_neg h2, sub_zero, zpow_one]; exact (hAi _ _).mul ciIntAt_q
  · have h3 : A l l' = 0 := by
      rcases hs with hs | hs
      · exact ciFine_zero hAt (by omega) (by omega)
      · omega
    rw [h3, zero_mul]; exact ciIntAt_zero
  · rw [if_neg h1, if_neg h2, sub_self, zpow_zero, mul_one]; exact hAi _ _
end Formalism.L2.Col
