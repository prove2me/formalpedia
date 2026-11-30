-- Prove2me | Theorems.hex_43.hex_fb.Thm_P2M_LateralTheory_DivDb_DegAll__poly_cont_7c2a10786ec0
-- name    : P2M_LateralTheory_DivDb_DegAll__poly_cont_7c2a10786ec0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:16.646428+00:00
-- url     : https://prove2.me/theorems/43fbe2b7-eb8e-5b84-baad-03e2709970e7
-- title:
--   P2 M Lateral Theory Div Db Deg All  poly cont 7c2a10786ec0: P2 M Lateral Theory Div Db Deg All  poly cont 7c2a10786ec0
-- statement:
--   The P2 M Lateral Theory Div Db Deg All  poly cont 7c2a10786ec0 construction uses the P2 M Lateral Theory Div Db Deg All  poly cont 7c2a10786ec0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/EntriesCont.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/EntriesCont.lean#L12-L18

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegAll₂
open LateralTheory.DivDb

theorem P2M_LateralTheory_DivDb_DegAll__poly_cont_7c2a10786ec0 {Γ K : Type} [TopologicalSpace Γ] [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {N : ℕ} {φ : Γ → Mat K N} (hφ : Continuous φ) (f : MP K N) :
    Continuous (fun g => MvPolynomial.aeval (fun p : Fin N × Fin N => φ g p.1 p.2) f) := by sorry

alias «LateralTheory».«DivDb».«DegAll₂».«poly_cont» := P2M_LateralTheory_DivDb_DegAll__poly_cont_7c2a10786ec0
