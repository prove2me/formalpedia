-- Prove2me | Theorems.hex_0d.hex_3b.Thm_Formalism_L2_SG_Pf_ZsVolLat_mem_locP
-- name    : Formalism.L2.SG.Pf.ZsVolLat.mem_locP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:53.87649+00:00
-- url     : https://prove2.me/theorems/0d3b0f76-60ee-522f-bd0a-bfe94bdd7d56
-- title:
--   Zs Vol Lat: mem loc P
-- statement:
--   The Zs Vol Lat construction uses the mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolCong.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolCong.lean#L14-L16

import Definitions.hex_1b.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OneMemDdPow
import Definitions.hex_ac.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCong
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3
import Theorems.hex_a4.hex_fb.Thm_PI_TCS_mem_locP
import Theorems.hex_f0.hex_60.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_mem_locP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolLat
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix IsDedekindDomain
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.ZsVolLat.mem_locP {W : Type*} [AddCommGroup W] [Module (𝓞 D.host.E) W] (p : Ideal (𝓞 D.host.E)) [p.IsPrime]
    (L : Submodule (𝓞 D.host.E) W) (x : W) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ p L ↔ ∃ t : 𝓞 D.host.E, t ∉ p ∧ t • x ∈ L := by sorry
