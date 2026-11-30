-- Prove2me | Theorems.hex_12.hex_25.Thm_PositivityTheory_RgUd_T_Alg_Iso2_iso_of_field
-- name    : PositivityTheory.RgUd.T.Alg.Iso2.iso_of_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:59.336813+00:00
-- url     : https://prove2.me/theorems/1225f8bf-c372-53aa-9b0b-4fe4f0b62cb7
-- title:
--   Iso2: iso of field
-- statement:
--   The Iso2 construction uses the iso of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L11-L34

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Iso2
variable {k : Type} [Field k] [CharZero k]

theorem PositivityTheory.RgUd.T.Alg.Iso2.iso_of_field {K W W' : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
    (σ : K →ₐ[k] Module.End k W) (σ' : K →ₐ[k] Module.End k W') (h : finrank k W = finrank k W') :
    ∃ φ : W ≃ₗ[k] W', ∀ c w, φ (σ c w) = σ' c (φ w) := by sorry
