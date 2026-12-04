-- Prove2me | solution 1 for Formalism.L2.Col.reduction_sum_superdiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:31:42.525494+00:00
-- url     : https://prove2.me/submissions/8e8d5c82-f060-40f9-8b73-7219a9e6354f

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range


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
theorem _root_.solution {k₀ r : ℕ} (hkr : k₀ < r) (M : ℕ → ℕ → E) (hM : ∀ p, p + 1 < r → IntAt P (M p (p + 1))) :
    redP P (∑ i ∈ Finset.range (k₀ - 1), M i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), M (k₀ + i) (k₀ + i + 1)) =
      ∑ i ∈ Finset.range (k₀ - 1), redP P (M i (i + 1)) + ∑ i ∈ Finset.range (r - k₀ - 1), redP P (M (k₀ + i) (k₀ + i + 1)) := by
  have h1 : ∀ i ∈ Finset.range (k₀ - 1), IntAt P (M i (i + 1)) := fun i hi => hM i (by have := Finset.mem_range.1 hi; omega)
  have h2 : ∀ i ∈ Finset.range (r - k₀ - 1), IntAt P (M (k₀ + i) (k₀ + i + 1)) :=
    fun i hi => hM (k₀ + i) (by have := Finset.mem_range.1 hi; omega)
  rw [reduction_add (ciIntAt_sum _ _ h1) (ciIntAt_sum _ _ h2), redP_sum _ _ h1, redP_sum _ _ h2]
end Formalism.L2.Col
