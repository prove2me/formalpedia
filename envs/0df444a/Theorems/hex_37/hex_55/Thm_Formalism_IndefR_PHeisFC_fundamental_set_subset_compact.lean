-- Prove2me | Theorems.hex_37.hex_55.Thm_Formalism_IndefR_PHeisFC_fundamental_set_subset_compact
-- name    : Formalism.IndefR.PHeisFC.fundamental_set_subset_compact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:53:39.673772+00:00
-- url     : https://prove2.me/theorems/37559c76-ea0a-5db0-a3d5-fdcc040fbba6
-- title:
--   PHeis FC: fundamental set subset compact
-- statement:
--   The PHeis FC construction uses the fundamental set subset compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFCA.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFCA.lean#L181-L186

import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_84.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompactAdele
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory IsDedekindDomain NumberField Topology
open scoped RestrictedProduct Classical
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable (F : Type) [Field F] [NumberField F]

theorem Formalism.IndefR.PHeisFC.fundamental_set_subset_compact : ∃ K : Set (AdeleRing (𝓞 F) F), IsCompact K ∧ F0 F ⊆ K := by sorry
