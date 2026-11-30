-- Prove2me | Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
-- name    : P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:56:27.531812+00:00
-- url     : https://prove2.me/theorems/31e59bd5-72e5-5979-842e-d795dffc3a1d
-- title:
--   P2 M Formalism L2 NC HC inv   db7a40f75b03: P2 M Formalism L2 NC HC inv   db7a40f75b03
-- statement:
--   The P2 M Formalism L2 NC HC inv   db7a40f75b03 construction uses the P2 M Formalism L2 NC HC inv   db7a40f75b03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L29-L29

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
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_L2_NC_HC_inv___db7a40f75b03 (χ : HC E) : (χ⁻¹).χ = χ.χ⁻¹ := by sorry

alias «Formalism».«L2».«NC».«HC».«inv_χ» := P2M_Formalism_L2_NC_HC_inv___db7a40f75b03

attribute [defeq] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
