-- Prove2me | Theorems.hex_35.hex_05.Thm_Formalism_L2_G_embRec_int
-- name    : Formalism.L2.G.embRec_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:36:29.123552+00:00
-- url     : https://prove2.me/theorems/3505a4fc-9c15-5a7d-9258-79cc3f815a4b
-- title:
--   G: emb Rec int
-- statement:
--   The G construction uses the emb Rec int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWRec.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWRec.lean#L53-L57

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
variable (w : D.what₂.places.Pl) [Fact (D.what₂.places.resChar w).Prime] (n : ℕ)

theorem Formalism.L2.G.embRec_int (x : D.what₂.LL) :
    (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
      embRec D w n x ∈ Set.range (algebraMap (ORec D w n) (KfRec D w n)) := by sorry
