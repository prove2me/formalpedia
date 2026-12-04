-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.smul_mem_sclLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:29:10.38821+00:00
-- url     : https://prove2.me/submissions/6ac7cb95-713b-4bdf-8fae-c50f7320fcf4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_08.hex_62.Thm_Formalism_L2_Col_ChainCounts_mem_sclLat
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
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {q N : ℕ} {e : ℕ → ℤ} {a : E} (ha : IntAt P a) {v : Sp E N}
    (hv : v ∈ LocE.sclLat P q N e) : a • v ∈ LocE.sclLat P q N e := by
  rw [mem_sclLat] at hv ⊢
  intro l
  have : ((q : E) ^ e l.1)⁻¹ * (a • v) l = a * (((q : E) ^ e l.1)⁻¹ * v l) := by
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [this]
  exact IntAt.mul ha (hv l)
end Formalism.L2.Col.ChainCounts
