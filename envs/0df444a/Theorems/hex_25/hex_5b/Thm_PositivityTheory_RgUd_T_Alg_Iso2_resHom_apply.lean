-- Prove2me | Theorems.hex_25.hex_5b.Thm_PositivityTheory_RgUd_T_Alg_Iso2_resHom_apply
-- name    : PositivityTheory.RgUd.T.Alg.Iso2.resHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:59.326566+00:00
-- url     : https://prove2.me/theorems/255b70f3-48ea-5323-abeb-9fe1931478c3
-- title:
--   Iso2: res Hom apply
-- statement:
--   The Iso2 construction uses the res Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/RestrictionHomomorphisms/ResHomApply.lean#L50-L51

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
variable {n : ℕ} {R : Type} [CommRing R] [Algebra k R]

theorem PositivityTheory.RgUd.T.Alg.Iso2.resHom_apply (ρ : R →ₐ[k] Module.End k (Fin n → k)) (e r : R) (x : LinearMap.range (ρ e)) :
    ((resHom ρ e r x : LinearMap.range (ρ e)) : Fin n → k) = ρ r x := by sorry
