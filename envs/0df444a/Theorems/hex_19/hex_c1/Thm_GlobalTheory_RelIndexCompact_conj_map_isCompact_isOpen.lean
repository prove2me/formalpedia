-- Prove2me | Theorems.hex_19.hex_c1.Thm_GlobalTheory_RelIndexCompact_conj_map_isCompact_isOpen
-- name    : GlobalTheory.RelIndexCompact.conj_map_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:09.673669+00:00
-- url     : https://prove2.me/theorems/19c14c70-065c-509f-817c-56bca6c92dff
-- title:
--   Rel Index Compact: conj map is Compact is Open
-- statement:
--   The Rel Index Compact construction uses the conj map is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfCompactOpen.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfCompactOpen.lean#L16-L29

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfCompactOpen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
open scoped Classical
open GlobalTheory GlobalTheory.RelIndexCompact

theorem GlobalTheory.RelIndexCompact.conj_map_isCompact_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (x : G) (hK : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    IsCompact ((K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G) ∧
      IsOpen ((K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G) := by sorry
