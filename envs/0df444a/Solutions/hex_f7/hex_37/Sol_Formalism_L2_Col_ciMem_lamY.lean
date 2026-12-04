-- Prove2me | solution 1 for Formalism.L2.Col.ciMem_lamY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:45:44.596096+00:00
-- url     : https://prove2.me/submissions/5e942a9f-d53e-47a4-a08e-3819ae432101

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_Col_ciInX_apply
import Theorems.hex_24.hex_ca.Thm_Formalism_L2_Col_ciInX_castAdd
import Theorems.hex_07.hex_c7.Thm_Formalism_L2_Col_ciScE_lt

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
theorem _root_.solution {n c : ℕ} (ex : ℕ → ℕ) (x : Sp E n) :
    Loc.inX E n c x ∈ LocE.lamY P q n c ex ↔ x ∈ stdAt E n P := by
  unfold LocE.lamY
  rw [ciMem_sclLat, ciMem_stdAt]
  constructor
  · intro h l
    have h1 := h (Fin.castAdd c l)
    rwa [ciInX_castAdd, Fin.val_castAdd, ciScE_lt _ l.2, zpow_zero, inv_one, one_mul] at h1
  · intro h m
    rw [ciInX_apply]
    by_cases hm : m.1 < n
    · rw [dif_pos hm, ciScE_lt _ hm, zpow_zero, inv_one, one_mul]
      exact h _
    · rw [dif_neg hm, mul_zero]
      exact ciIntAt_zero
end Formalism.L2.Col
