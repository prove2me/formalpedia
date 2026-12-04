-- Prove2me | Theorems.hex_48.hex_82.Thm_P2M_Formalism_L2_Ker_reduction_sum__69c0475e2ddf
-- name    : P2M_Formalism_L2_Ker_reduction_sum__69c0475e2ddf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:49.880419+00:00
-- url     : https://prove2.me/theorems/488235c6-a3a4-5b31-ab66-27127d3506c4
-- title:
--   P2 M Formalism L2 Ker reduction sum  69c0475e2ddf: P2 M Formalism L2 Ker reduction sum  69c0475e2ddf
-- statement:
--   The P2 M Formalism L2 Ker reduction sum  69c0475e2ddf construction uses the P2 M Formalism L2 Ker reduction sum  69c0475e2ddf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColInst.lean#L986-L994
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColInst.lean#L986-L994

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem P2M_Formalism_L2_Ker_reduction_sum__69c0475e2ddf {ι : Type} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IntAt P (f i)) :
    redP P (∑ i ∈ s, f i) = ∑ i ∈ s, redP P (f i) := by sorry

alias «Formalism».«L2».«Ker».«reduction_sum₃» := P2M_Formalism_L2_Ker_reduction_sum__69c0475e2ddf
