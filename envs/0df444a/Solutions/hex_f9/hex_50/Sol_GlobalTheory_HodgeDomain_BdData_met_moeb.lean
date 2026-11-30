-- Prove2me | solution 1 for GlobalTheory.HodgeDomain.BdData.met_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:40:16.193005+00:00
-- url     : https://prove2.me/submissions/ad2979b6-4ef8-4117-9acd-e2f7a80ed5bf

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
import Theorems.hex_07.hex_e5.Thm_GlobalTheory_HodgeDomain_autE_blkMet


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
theorem _root_.solution {γ : ι → GL (Fin p ⊕ Fin q) ℂ} (hγ : γ ∈ Γ) {z : Pt ι p q} (hz : z ∈ DomI ι p q) (τ : ι) :
    (autE (γ τ) (z τ))ᴴ * B.met (moebI γ z) τ * autE (γ τ) (z τ) = B.met z τ := by
  unfold met
  rw [autE_blkMet, B.metW_inv γ hγ z hz τ, B.metOm_inv γ hγ z hz τ]
end GlobalTheory.HodgeDomain.BdData
