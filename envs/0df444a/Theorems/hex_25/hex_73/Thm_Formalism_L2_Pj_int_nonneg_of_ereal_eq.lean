-- Prove2me | Theorems.hex_25.hex_73.Thm_Formalism_L2_Pj_int_nonneg_of_ereal_eq
-- name    : Formalism.L2.Pj.int_nonneg_of_ereal_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:56.217543+00:00
-- url     : https://prove2.me/theorems/25734fce-f3c4-5f01-8073-42d9daa7f4ac
-- title:
--   Pj: int nonneg of ereal eq
-- statement:
--   The Pj construction uses the int nonneg of ereal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L26-L31

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_e0.hex_d4.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTieA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0

theorem Formalism.L2.Pj.int_nonneg_of_ereal_eq {x e : ℤ} {w : EReal} (he : 0 ≤ e) (hw : 0 ≤ w)
    (h : (((x : ℤ) : ℝ) : EReal) = (((e : ℤ) : ℝ) : EReal) * w) : 0 ≤ x := by sorry
