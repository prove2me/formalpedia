-- Prove2me | Theorems.hex_18.hex_97.Thm_Formalism_L2_GenusGluing_Gen_loc_hcompl_prop
-- name    : Formalism.L2.GenusGluing.Gen.loc_hcompl_prop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:09.021118+00:00
-- url     : https://prove2.me/theorems/18975338-85c1-5d8c-8efb-6a58bd12b662
-- title:
--   Gen: loc hcompl prop
-- statement:
--   The Gen construction uses the loc hcompl prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/CommensurableHolds.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/CommensurableHolds.lean#L17-L31

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.loc_hcompl_prop (PP : Pl E) (s : 𝓞 E) (hs : s ∈ Formalism.HermitianLatticesTheory.hcompl (K := E) PP.asIdeal) :
    s ∉ PP.asIdeal ∧ starO s ∉ PP.asIdeal := by sorry
