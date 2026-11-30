-- Prove2me | Theorems.hex_29.hex_7a.Thm_Formalism_L2_SG_LocVolKap_map_mulVec_rhoV
-- name    : Formalism.L2.SG.LocVolKap.map_mulVec_rhoV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:25:58.104184+00:00
-- url     : https://prove2.me/theorems/297a51f7-9be9-4ca9-9e86-c591729af9b2
-- title:
--   Loc Vol Kap: map mul Vec rho V
-- statement:
--   The Loc Vol Kap construction uses the map mul Vec rho V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L139-L144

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

theorem Formalism.L2.SG.LocVolKap.map_mulVec_rhoV (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) (w : Fin I.n → I.E ⊗[I.F] Af I.F) :
    (M.map (rhoE I v)) *ᵥ rhoV I v w = rhoV I v (M *ᵥ w) := by sorry
