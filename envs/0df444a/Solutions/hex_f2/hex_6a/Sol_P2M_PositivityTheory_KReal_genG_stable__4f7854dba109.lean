-- Prove2me | solution 1 for P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:44:04.478056+00:00
-- url     : https://prove2.me/submissions/069fbcf6-f453-49d0-8896-00adca894e93

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace PositivityTheory.KReal
theorem _root_.solution (act : Mat r s →ₗ[ℂ] Module.End ℂ M) (S : Submodule ℂ M) :
    ∀ W, ∀ x ∈ genG act S, act W x ∈ genG act S := by
  intro W x hx
  simp only [genG, Submodule.mem_sInf, Set.mem_setOf_eq] at hx ⊢
  intro N hN
  exact hN.2 W x (hx N hN)
end PositivityTheory.KReal
