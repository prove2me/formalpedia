-- Prove2me | Theorems.hex_0a.hex_59.Thm_P2M_GlobalTheory_Shin_rootSum_map_pull__245d35c2c89c
-- name    : P2M_GlobalTheory_Shin_rootSum_map_pull__245d35c2c89c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:44.586949+00:00
-- url     : https://prove2.me/theorems/0a592d89-35e4-566b-b188-0e48bad8d95a
-- title:
--   P2 M Global Theory Shin root Sum map pull  245d35c2c89c: P2 M Global Theory Shin root Sum map pull  245d35c2c89c
-- statement:
--   The P2 M Global Theory Shin root Sum map pull  245d35c2c89c construction uses the P2 M Global Theory Shin root Sum map pull  245d35c2c89c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNorm.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNorm.lean#L9-L20

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_30.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem P2M_GlobalTheory_Shin_rootSum_map_pull__245d35c2c89c {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ) (k : ℕ) (P : F[X]) :
    rootSum θ k (P.map (algebraMap F F')) = rootSum (pullθ ι θ) k P := by sorry

alias «GlobalTheory».«Shin».«rootSum_map_pullθ» := P2M_GlobalTheory_Shin_rootSum_map_pull__245d35c2c89c
