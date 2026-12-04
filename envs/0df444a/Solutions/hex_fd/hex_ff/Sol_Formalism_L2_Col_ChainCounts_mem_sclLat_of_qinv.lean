-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.mem_sclLat_of_qinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:28:49.038096+00:00
-- url     : https://prove2.me/submissions/d725dcb3-8303-492e-a066-9638e77f1213

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_79.hex_b5.Thm_Formalism_L2_Col_ChainCounts_intAt_zpow_mul
import Theorems.hex_08.hex_62.Thm_Formalism_L2_Col_ChainCounts_mem_sclLat
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (N : ℕ) {e e' : ℕ → ℤ} (h : ∀ l : Fin N, e' l.1 ≤ e l.1 + 1)
    {w : Sp E N} (hw : ((qOf P : E))⁻¹ • w ∈ LocE.sclLat P (qOf P) N e) : w ∈ LocE.sclLat P (qOf P) N e' := by
  rw [mem_sclLat] at hw ⊢
  intro l
  have hq := qOf_ne_zero (E := E) P
  have key : ((qOf P : E) ^ e' l.1)⁻¹ * w l =
      (qOf P : E) ^ (e l.1 + 1 - e' l.1) * (((qOf P : E) ^ e l.1)⁻¹ * ((qOf P : E)⁻¹ • w) l) := by
    rw [zpow_sub₀ hq, zpow_add₀ hq, zpow_one, Pi.smul_apply, smul_eq_mul]
    have h1 : (qOf P : E) ^ e l.1 ≠ 0 := zpow_ne_zero _ hq
    have h2 : (qOf P : E) ^ e' l.1 ≠ 0 := zpow_ne_zero _ hq
    field_simp
  rw [key]
  exact intAt_zpow_mul P (by have := h l; omega) (hw l)
end Formalism.L2.Col.ChainCounts
