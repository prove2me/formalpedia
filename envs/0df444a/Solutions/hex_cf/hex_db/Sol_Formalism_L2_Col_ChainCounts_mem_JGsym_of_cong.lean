-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.mem_JGsym_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:20.928852+00:00
-- url     : https://prove2.me/submissions/f94bfe7b-aa84-4395-866b-9e750c6a795c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_ChainCounts_mem_flagU_iff
import Theorems.hex_ca.hex_f8.Thm_Formalism_L2_Col_ChainCounts_stab_flagS_of_cong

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
    (k₀ rS r t : ℕ) : κ ∈ LocE.JGsym P (qOf P) k₀ rS r t n c := by
  unfold LocE.JGsym
  exact Subgroup.mem_inf.2 ⟨hs, mem_flagU_iff.2 ⟨fun s _ => (stab_flagS_of_cong P hs hc k₀ rS s).1, fun s _ =>
    ⟨(stab_flagS_of_cong P hs hc k₀ rS s).1, (stab_flagS_of_cong P hs hc k₀ rS s).2 _⟩⟩⟩
end Formalism.L2.Col.ChainCounts
