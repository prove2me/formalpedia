-- Prove2me | Theorems.hex_32.hex_7e.Thm_KStar_Selmer_length_kernel_fraction_module_eq_addVal_det
-- name    : KStar.Selmer.length_kernel_fraction_module_eq_addVal_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:18.948451+00:00
-- url     : https://prove2.me/theorems/327ef4a6-416f-44cd-bd0e-75f7188415a2
-- title:
--   Selmer: length kernel fraction module eq add Val det
-- statement:
--   The Selmer construction uses the length kernel fraction module eq add Val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthFrac.lean#L120-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthFrac.lean#L120-L142

import Definitions.hex_10.hex_c3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthDet
import Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {n : Type*} [Fintype n] [DecidableEq n]
  {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]

theorem KStar.Selmer.length_kernel_fraction_module_eq_addVal_det (Φ : Matrix n n O) :
    Module.length O (H1c Φ (FracMod O K)) = IsDiscreteValuationRing.addVal O Φ.det := by sorry
