-- Prove2me | Theorems.hex_31.hex_64.Thm_P2M_Formalism_L2_Ker_reduction_natCast_eq_zero__6105ab825a7e
-- name    : P2M_Formalism_L2_Ker_reduction_natCast_eq_zero__6105ab825a7e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:27.518491+00:00
-- url     : https://prove2.me/theorems/3164e9dc-dba5-58c7-9519-fc58871b8d06
-- title:
--   P2 M Formalism L2 Ker reduction nat Cast eq zero  6105ab825a7e: P2 M Formalism L2 Ker reduction nat Cast eq zero  6105ab825a7e
-- statement:
--   The P2 M Formalism L2 Ker reduction nat Cast eq zero  6105ab825a7e construction uses the P2 M Formalism L2 Ker reduction nat Cast eq zero  6105ab825a7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColInst.lean#L948-L952
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ColInst.lean#L948-L952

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

theorem P2M_Formalism_L2_Ker_reduction_natCast_eq_zero__6105ab825a7e (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) : redP P (q : E) = 0 := by sorry

alias «Formalism».«L2».«Ker».«reduction_natCast_eq_zero₂» := P2M_Formalism_L2_Ker_reduction_natCast_eq_zero__6105ab825a7e
