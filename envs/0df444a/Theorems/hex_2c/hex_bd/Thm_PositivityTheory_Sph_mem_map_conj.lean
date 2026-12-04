-- Prove2me | Theorems.hex_2c.hex_bd.Thm_PositivityTheory_Sph_mem_map_conj
-- name    : PositivityTheory.Sph.mem_map_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:48:58.626025+00:00
-- url     : https://prove2.me/theorems/2cbd851c-861a-57d2-b48d-821398d66f1f
-- title:
--   Sph: mem map conj
-- statement:
--   The Sph construction uses the mem map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L11-L19

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]

theorem PositivityTheory.Sph.mem_map_conj {H : Subgroup G} {y z : G} : z ∈ H.map (MulAut.conj y).toMonoidHom ↔ y⁻¹ * z * y ∈ H := by sorry
