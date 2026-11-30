-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.mem_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:35:51.614023+00:00
-- url     : https://prove2.me/submissions/afdec486-8215-481e-b0cb-681b5e623b3e

import Mathlib
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution {K O V : Type} [Field K] [AddCommGroup V] [Module K V] (ρ : O → V →ₗ[K] V)
    (χ : O → K) (x : V) : x ∈ eig ρ χ ↔ ∀ a, ρ a x = χ a • x := by
  simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
end PositivityTheory.HtPt.Ch
