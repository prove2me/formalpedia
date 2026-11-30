-- Prove2me | Theorems.hex_1f.hex_2e.Thm_Formalism_L2_SG_LocVolKap_kap_smul_ratTup
-- name    : Formalism.L2.SG.LocVolKap.kap_smul_ratTup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:47.028592+00:00
-- url     : https://prove2.me/theorems/1f2e6e9c-4a0f-57fd-9a98-1b67f83eed49
-- title:
--   Loc Vol Kap: kap smul rat Tup
-- statement:
--   The Loc Vol Kap construction uses the kap smul rat Tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L146-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L146-L149

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))

theorem Formalism.L2.SG.LocVolKap.kap_smul_ratTup {a : ℕ} (x : I.Gf) (Y : Fin a → Fin I.n → I.E) (b : Fin a) :
    ((kap I v x) • ratTup (F := I.F) (Fv I.F v) Y) b = rhoV I v (I.fmat x *ᵥ incl I (Y b)) := by sorry
