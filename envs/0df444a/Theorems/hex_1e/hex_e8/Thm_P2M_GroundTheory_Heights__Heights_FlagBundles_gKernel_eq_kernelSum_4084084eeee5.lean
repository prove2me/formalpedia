-- Prove2me | Theorems.hex_1e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eq_kernelSum_4084084eeee5
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eq_kernelSum_4084084eeee5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:07.857858+00:00
-- url     : https://prove2.me/theorems/1ee82b91-011c-44e7-aac0-94b4338f85f3
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eq kernel Sum 4084084eeee5: P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eq kernel Sum 4084084eeee5
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eq kernel Sum 4084084eeee5 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles g Kernel eq kernel Sum 4084084eeee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L76-L77

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eq_kernelSum_4084084eeee5 (R : Type*) [CommRing R] (k : ℕ) :
    gKernel R k = kernelSum (X 0 : MvPolynomial (Fin 2) R) (X 1) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«gKernel_eq_kernelSum» := P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_eq_kernelSum_4084084eeee5
