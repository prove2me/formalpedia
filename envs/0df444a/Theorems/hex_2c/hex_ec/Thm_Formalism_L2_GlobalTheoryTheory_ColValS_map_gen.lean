-- Prove2me | Theorems.hex_2c.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_map_gen
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.map_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T01:07:31.141172+00:00
-- url     : https://prove2.me/theorems/2cecda39-d294-54ac-9827-82dbf7185405
-- title:
--   Col Val S: map gen
-- statement:
--   The Col Val S construction uses the map gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L147-L151

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.map_gen {n : ℕ} (r : D.what₂.LL) (f : D.what₂.Tau → MvPolynomial (Fin n × Fin n) ℤ) :
    MvPolynomial.map D.what₂.embLL (r • Formalism.MainNotions.flipTwoThree.ten (fun τ => MvPolynomial.map (Int.castRingHom D.what₂.LL) (f τ))) =
      D.what₂.embLL r • Formalism.MainNotions.flipTwoThree.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ)) := by sorry
