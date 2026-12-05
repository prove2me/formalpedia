-- Prove2me | Theorems.hex_0d.hex_c3.Thm_GlobalTheory_SplitHecke_gInt_inv_mul_of_map_eq
-- name    : GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:33.866113+00:00
-- url     : https://prove2.me/theorems/0dc3844e-cb03-5362-81e7-96f27ec615bc
-- title:
--   Split Hecke: g Int inv mul of map eq
-- statement:
--   The Split Hecke construction uses the g Int inv mul of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEq.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GlIntegralInvMulOfLatticeMapEq.lean#L56-L67

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlIntegralInvMulOfLatticeMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplitHecke
open Matrix

theorem GlobalTheory.SplitHecke.gInt_inv_mul_of_map_eq : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (r : ℕ)
    (h h' : GL (Fin r) K),
    (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map
        (((h : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) =
      (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map
        (((h' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) →
    GInt O (h⁻¹ * h') := by sorry
