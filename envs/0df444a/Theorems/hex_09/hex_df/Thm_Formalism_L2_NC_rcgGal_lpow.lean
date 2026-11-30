-- Prove2me | Theorems.hex_09.hex_df.Thm_Formalism_L2_NC_rcgGal_lpow
-- name    : Formalism.L2.NC.rcgGal_lpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:19:13.717008+00:00
-- url     : https://prove2.me/theorems/09df0120-8360-41a8-8b0a-61dc1f4ed74f
-- title:
--   NC: rcg Gal lpow
-- statement:
--   The NC construction uses the rcg Gal lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L321-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L321-L355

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

theorem Formalism.L2.NC.rcgGal_lpow [IsTopologicalGroup (G E Ω)] [CompactSpace (G E Ω)] (c : Ω ≃+* Ω) (l : ℕ)
    (Q : Set (HeightOneSpectrum (𝓞 E))) (hO : IsOpen ((rcgKer c l Q : Subgroup (G E Ω)) : Set (G E Ω))) (x : RCGGal c l Q) : ∃ n : ℕ, x ^ (l ^ n) = 1 := by sorry
