-- Prove2me | Theorems.hex_1c.hex_ae.Thm_PositivityTheory_RgUd_T_Desc_Asm_P_mem_Bz
-- name    : PositivityTheory.RgUd.T.Desc.Asm.P_mem_Bz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:50:13.201725+00:00
-- url     : https://prove2.me/theorems/1cae2c34-b970-5468-8799-d12ee614e52a
-- title:
--   Asm: P mem Bz
-- statement:
--   The Asm construction uses the P mem Bz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/NilpotentPowers/IsNilpotentPowSub.lean#L97-L98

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

theorem PositivityTheory.RgUd.T.Desc.Asm.P_mem_Bz {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {x} (hx : x ∈ Bz Z) (P : k[X]) :
    aeval x P ∈ Bz Z := by sorry
