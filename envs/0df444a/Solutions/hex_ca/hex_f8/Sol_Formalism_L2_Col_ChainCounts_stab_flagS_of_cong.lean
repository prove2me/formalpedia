-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.stab_flagS_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:38:01.851034+00:00
-- url     : https://prove2.me/submissions/e5c5f3b9-b969-4e1b-9db0-4dc3a9666d37

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_9d.hex_ed.Thm_Formalism_L2_Col_ChainCounts_mem_stabL_iff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_Col_ChainCounts_bvecG_mem
import Theorems.hex_9c.hex_3d.Thm_Formalism_L2_Col_ChainCounts_flagS_le
import Theorems.hex_4e.hex_be.Thm_Formalism_L2_Col_ChainCounts_mem_flagS_of_qinv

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
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {n c : ℕ} {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hs : κ ∈ stabL E (n + c) (LocE.lamY P (qOf P) n c fun i => i + 1))
    (hc : ∀ x ∈ LocE.lamY P (qOf P) n c (fun i => i + 1), ((qOf P : E))⁻¹ • (κ x - x) ∈ LocE.lamY P (qOf P) n c fun i => i + 1)
    (k₀ rS s : ℕ) :
    κ ∈ stabL E (n + c) (LocE.flagS P (qOf P) k₀ rS n c s) ∧
      ∀ s', κ (LocE.bvecG E (qOf P) k₀ n c s') - LocE.bvecG E (qOf P) k₀ n c s' ∈ LocE.flagS P (qOf P) k₀ rS n c s := by
  refine ⟨mem_stabL_iff.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun s' => mem_flagS_of_qinv P k₀ rS n c s (hc _ (bvecG_mem P k₀ n c s'))⟩
  · have hxΛ : x ∈ LocE.lamY P (qOf P) n c fun i => i + 1 := (mem_stabL_iff.1 hs x).1 (flagS_le P k₀ rS n c s hx)
    have h1 := mem_flagS_of_qinv P k₀ rS n c s (hc x hxΛ)
    have : x = κ x - (κ x - x) := by abel
    rw [this]
    exact sub_mem hx h1
  · have hxΛ := flagS_le P k₀ rS n c s hx
    have h1 := mem_flagS_of_qinv P k₀ rS n c s (hc x hxΛ)
    have : κ x = (κ x - x) + x := by abel
    rw [this]
    exact add_mem h1 hx
end Formalism.L2.Col.ChainCounts
