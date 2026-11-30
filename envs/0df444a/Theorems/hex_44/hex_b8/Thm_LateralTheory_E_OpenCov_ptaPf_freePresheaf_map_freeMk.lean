-- Prove2me | Theorems.hex_44.hex_b8.Thm_LateralTheory_E_OpenCov_ptaPf_freePresheaf_map_freeMk
-- name    : LateralTheory.E.OpenCov_ptaPf.freePresheaf_map_freeMk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:55.868345+00:00
-- url     : https://prove2.me/theorems/44b8f114-3bc9-539c-bb14-30aac28d1e2c
-- title:
--   Open Cov pta Pf: free Presheaf map free Mk
-- statement:
--   The Open Cov pta Pf construction uses the free Presheaf map free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L32-L36

import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Definitions.hex_53.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_OpenCovPtaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.OpenCov_ptaPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.OpenCov_ptaPf.freePresheaf_map_freeMk {P Q : PSh} (φ : P ⟶ Q) (W : Scheme.{0}ᵒᵖ) (x : P.obj W) :
    ((freeP R).map φ).app W (gen R P x) = gen R Q (φ.app W x) := by sorry
