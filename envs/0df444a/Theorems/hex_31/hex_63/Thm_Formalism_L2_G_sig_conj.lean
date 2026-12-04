-- Prove2me | Theorems.hex_31.hex_63.Thm_Formalism_L2_G_sig_conj
-- name    : Formalism.L2.G.sig_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:29.415078+00:00
-- url     : https://prove2.me/theorems/3163157c-4952-5f76-9750-72445a8a5bfd
-- title:
--   G: sig conj
-- statement:
--   The G construction uses the sig conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteClassSetOfFiniteIndex.lean#L46-L48

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.G.sig_conj (hc : CMData F E) (τ : E →+* ℂ) : τ.comp (hc.sig : E →+* E) = (starRingEnd ℂ).comp τ := by sorry
