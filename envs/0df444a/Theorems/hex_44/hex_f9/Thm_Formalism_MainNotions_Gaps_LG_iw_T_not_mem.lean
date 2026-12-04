-- Prove2me | Theorems.hex_44.hex_f9.Thm_Formalism_MainNotions_Gaps_LG_iw_T_not_mem
-- name    : Formalism.MainNotions.Gaps.LG.iw_T_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:19.102666+00:00
-- url     : https://prove2.me/theorems/44f9c7fd-dac8-5d49-b5a1-350e234e4d96
-- title:
--   LG: iw T not mem
-- statement:
--   The LG construction uses the iw T not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLoc.lean#L593-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLoc.lean#L593-L604

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Gaps.LG.iw_T_not_mem {T : ℕ} {pz : 𝓞 H.E} {piG : Fin 2 → 𝓞 H.E} (h : LevHyp H T pz piG) (i : Fin 2)
    (v : HeightOneSpectrum (𝓞 H.F)) (hv : (H.g i : 𝓞 H.F) ∈ v.asIdeal) : (T : 𝓞 H.F) ∉ v.asIdeal := by sorry
