-- Prove2me | Theorems.hex_3c.hex_47.Thm_Formalism_L2_NC_rcgGal_finite
-- name    : Formalism.L2.NC.rcgGal_finite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:44:33.891941+00:00
-- url     : https://prove2.me/theorems/3c473f97-5fda-5ea9-bb2a-0242937c97e2
-- title:
--   NC: rcg Gal finite
-- statement:
--   The NC construction uses the rcg Gal finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L317-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L317-L319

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

theorem Formalism.L2.NC.rcgGal_finite [IsTopologicalGroup (G E Ω)] [CompactSpace (G E Ω)] (c : Ω ≃+* Ω) (l : ℕ)
    (Q : Set (HeightOneSpectrum (𝓞 E))) (hO : IsOpen ((rcgKer c l Q : Subgroup (G E Ω)) : Set (G E Ω))) : Finite (RCGGal c l Q) := by sorry
