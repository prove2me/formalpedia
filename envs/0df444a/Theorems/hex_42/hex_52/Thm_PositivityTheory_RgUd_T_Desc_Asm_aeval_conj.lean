-- Prove2me | Theorems.hex_42.hex_52.Thm_PositivityTheory_RgUd_T_Desc_Asm_aeval_conj
-- name    : PositivityTheory.RgUd.T.Desc.Asm.aeval_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:50:12.282253+00:00
-- url     : https://prove2.me/theorems/425261be-35d3-5618-977b-52b4d7b6d4af
-- title:
--   Asm: aeval conj
-- statement:
--   The Asm construction uses the aeval conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L25-L29

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.Asm.aeval_conj (g : GL (Fin n) k) (x : Matrix (Fin n) (Fin n) k) (P : k[X]) :
    aeval (g.val * x * g⁻¹.val) P = g.val * aeval x P * g⁻¹.val := by sorry
