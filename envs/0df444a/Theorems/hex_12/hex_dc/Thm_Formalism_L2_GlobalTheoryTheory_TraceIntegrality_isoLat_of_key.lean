-- Prove2me | Theorems.hex_12.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_isoLat_of_key
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isoLat_of_key
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:50.238934+00:00
-- url     : https://prove2.me/theorems/12dc2578-ab49-53fb-ab65-fdf8885ba00e
-- title:
--   Trace Integrality: iso Lat of key
-- statement:
--   The Trace Integrality construction uses the iso Lat of key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsKey.lean#L24-L51

import Definitions.hex_86.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsDual
import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.isoLat_of_key (S : HSpace E) (b b' : Module.Basis (Fin S.rank) E S.V) (L L' : Submodule (𝓞 E) S.V)
    (h : keyOf S b L = keyOf S b' L') : IsoLat S L L' := by sorry
