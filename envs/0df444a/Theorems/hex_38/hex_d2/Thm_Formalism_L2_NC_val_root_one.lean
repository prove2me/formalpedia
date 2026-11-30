-- Prove2me | Theorems.hex_38.hex_d2.Thm_Formalism_L2_NC_val_root_one
-- name    : Formalism.L2.NC.val_root_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:56:21.729525+00:00
-- url     : https://prove2.me/theorems/38d23d2d-a888-5000-918b-7c48af79a9ed
-- title:
--   NC: val root one
-- statement:
--   The NC construction uses the val root one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L158-L164

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem Formalism.L2.NC.val_root_one (A : ValuationSubring Ω) {x : Ω} {N : ℕ} (hN : N ≠ 0) (hx : x ^ N = 1) : A.valuation x = 1 := by sorry
