-- Prove2me | Theorems.hex_3b.hex_da.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_inclR__4f1db4a08a5a
-- name    : P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_inclR__4f1db4a08a5a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:23.758053+00:00
-- url     : https://prove2.me/theorems/3bda29e0-c3f0-4c55-98b0-15007552548f
-- title:
--   P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R incl R  4f1db4a08a5a: P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R incl R  4f1db4a08a5a
-- statement:
--   The P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R incl R  4f1db4a08a5a construction uses the P2 M Formalism L2 SG Pf Nc X Int Witt Pf sig R incl R  4f1db4a08a5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWitt.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWitt.lean#L21-L23

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_0a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittOEv
import Definitions.hex_41.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlgWittAlt
import Definitions.hex_09.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittGS
import Definitions.hex_ea.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LamAEAlt
import Definitions.hex_e0.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TensTop
import Definitions.hex_1d.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcX.KfOrbPf Formalism.L2.SG.Pf.NcX.IntWittAlg
open scoped TensorProduct

theorem P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_inclR__4f1db4a08a5a {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) (e : E) : sigR R σ (inclR R e) = inclR R (σ e) := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcX».«IntWittPf».«sigR_inclR'» := P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_sigR_inclR__4f1db4a08a5a
