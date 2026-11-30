-- Prove2me | Theorems.hex_36.hex_3f.Thm_PositivityTheory_RgUd_T_Desc_SLF_exists_distr_on
-- name    : PositivityTheory.RgUd.T.Desc.SLF.exists_distr_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:04.184549+00:00
-- url     : https://prove2.me/theorems/363f9acd-bbd3-50e5-9871-e239693cd002
-- title:
--   SLF: exists distr on
-- statement:
--   The SLF construction uses the exists distr on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/DistrC.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/DistrC.lean#L17-L39

import Definitions.hex_f5.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_IsClosedGzS
import Definitions.hex_0a.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_ExistsQuotientHomeo
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Definitions.hex_18.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FiberLocalization_EqZeroOfFiberEquivariant
import Definitions.hex_4f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FiberLocalization_EqZeroOfFiberEquivariantSB
import Definitions.hex_31.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_DistrC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.PfBern.Loc
variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [TotallyDisconnectedSpace S]

theorem PositivityTheory.RgUd.T.Desc.SLF.exists_distr_on (ξ : (S → ℂ) →ₗ[ℂ] ℂ) {C : Set S} (hC : IsClosed C)
    (hξ : ∀ f ∈ supportedIn (Set.univ : Set S), (∀ p ∈ C, f p = 0) → ξ f = 0) :
    ∃ D : Distr C, ∀ f : SC S, ξ f = D (restr hC f) := by sorry
