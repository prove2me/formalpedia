-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.BdData.met_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:43.63406+00:00
-- url     : https://prove2.me/submissions/2a5244c3-e206-494c-b6ac-9f3271a2fa8c

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_b7.hex_81.Thm_GlobalTheory_HodgeDomain_blkMet_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}
open GlobalTheory.HodgeDomain.BdData
variable {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (B : BdData ι p q Γ)
namespace GlobalTheory.HodgeDomain.BdData
theorem _root_.solution {z : Pt ι p q} (hz : z ∈ DomI ι p q) (τ : ι) : (B.met z τ).PosDef := by
  unfold met
  exact blkMet_posDef (B.metW_pos z hz τ) (B.metOm_pos z hz τ)
end GlobalTheory.HodgeDomain.BdData
