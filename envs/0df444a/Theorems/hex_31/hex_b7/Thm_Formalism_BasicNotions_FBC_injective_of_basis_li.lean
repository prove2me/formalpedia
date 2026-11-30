-- Prove2me | Theorems.hex_31.hex_b7.Thm_Formalism_BasicNotions_FBC_injective_of_basis_li
-- name    : Formalism.BasicNotions.FBC.injective_of_basis_li
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:16.169052+00:00
-- url     : https://prove2.me/theorems/31b7aed3-3d2c-4e3b-a54f-0ce485a5653b
-- title:
--   FBC: injective of basis li
-- statement:
--   The FBC construction uses the injective of basis li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L270-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L270-L278

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing

theorem Formalism.BasicNotions.FBC.injective_of_basis_li {F X Y ι : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (f : X →ₗ[F] Y) (b : Basis ι F X) (h : LinearIndependent F (f ∘ b)) : Function.Injective f := by sorry
