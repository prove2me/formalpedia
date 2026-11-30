-- Prove2me | Theorems.hex_01.hex_bd.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121
-- name    : P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:38.267075+00:00
-- url     : https://prove2.me/theorems/01bd8bec-33dd-5ac7-a9a6-ea03908af75a
-- title:
--   P2 M Formalism L2 SG Pf PCount BI F  mk 678d66023121: P2 M Formalism L2 SG Pf PCount BI F  mk 678d66023121
-- statement:
--   The P2 M Formalism L2 SG Pf PCount BI F  mk 678d66023121 construction uses the P2 M Formalism L2 SG Pf PCount BI F  mk 678d66023121 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L260-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L260-L261

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {C₁ C₂ : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {α₁ : C₁ →ₗ[R] Qt R} {α₂ : C₂ →ₗ[R] Qt R} {β₁ : C₁} {β₂ : C₂} {u : E} (hu : IsUnit u)
  (hb₁ : α₁ β₁ + (Rs R).mkQ u = 0) (hb₂ : α₂ β₂ + (Rs R).mkQ u = 0)

theorem P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121 (φ : IsoT R β₁ β₂ α₁ α₂) (x : NF α₁) :
    (Fψ hu hb₁ hb₂ φ).1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (PhiN φ.1 φ.2.2 x) := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«BI».«Fψ_mk» := P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121
