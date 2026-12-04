-- Prove2me | Theorems.hex_37.hex_bb.Thm_Formalism_L2_Ker_ab_read_int
-- name    : Formalism.L2.Ker.ab_read_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:41.683311+00:00
-- url     : https://prove2.me/theorems/37bb28e8-57f1-5161-a275-87a488dc05d0
-- title:
--   Ker: ab read int
-- statement:
--   The Ker construction uses the ab read int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L84-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L84-L105

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Ker.ab_read_int {P Q : HeightOneSpectrum (𝓞 E)} (h : P ≠ Q) {r : 𝓞 E} (hr : r ≠ 0) :
    ∃ b : 𝓞 E, b ≠ 0 ∧ OneAt P (algebraMap (𝓞 E) E b / algebraMap (𝓞 E) E r) ∧ OneAt Q (algebraMap (𝓞 E) E b) := by sorry
