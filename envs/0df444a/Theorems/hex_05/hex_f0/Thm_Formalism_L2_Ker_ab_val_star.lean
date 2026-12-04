-- Prove2me | Theorems.hex_05.hex_f0.Thm_Formalism_L2_Ker_ab_val_star
-- name    : Formalism.L2.Ker.ab_val_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:29:02.602687+00:00
-- url     : https://prove2.me/theorems/05f097c4-8b2b-5d35-abd9-9f054dab1663
-- title:
--   Ker: ab val star
-- statement:
--   The Ker construction uses the ab val star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L173-L177

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Ker.ab_val_star (P : HeightOneSpectrum (𝓞 E)) (a : E) : (conjPrime₂ P).valuation E (star a) = P.valuation E a := by sorry
