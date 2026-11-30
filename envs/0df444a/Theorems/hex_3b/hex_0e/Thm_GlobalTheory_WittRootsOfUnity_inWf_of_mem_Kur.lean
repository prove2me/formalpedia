-- Prove2me | Theorems.hex_3b.hex_0e.Thm_GlobalTheory_WittRootsOfUnity_inWf_of_mem_Kur
-- name    : GlobalTheory.WittRootsOfUnity.inWf_of_mem_Kur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:26:34.118947+00:00
-- url     : https://prove2.me/theorems/3b0e653a-074c-5004-94c6-89609bbdb53f
-- title:
--   Witt Roots Of Unity: in Wf of mem Kur
-- statement:
--   The Witt Roots Of Unity construction uses the in Wf of mem Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L350-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L350-L361

import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.WittRootsOfUnity

theorem GlobalTheory.WittRootsOfUnity.inWf_of_mem_Kur {p : ℕ} [inst : Fact (Nat.Prime p)] {x : ℂ_[p]}
    (hx : x ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p) : Formalism.MainNotions.GL3Theta.InWf x := by sorry
