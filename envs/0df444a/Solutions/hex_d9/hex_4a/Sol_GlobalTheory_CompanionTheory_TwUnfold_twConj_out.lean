-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.twConj_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:04:01.848745+00:00
-- url     : https://prove2.me/submissions/2ae11bdc-1d61-4a3b-99e9-30afe7f6dc75

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_fa.hex_d1.Thm_GlobalTheory_CompanionTheory_TwUnfold_twConj_map_mul
import Theorems.hex_22.hex_c4.Thm_GlobalTheory_CompanionTheory_TwUnfold_map_repR
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution (ι : R →* G) (θ : Monoid.End G) (θR : Monoid.End R) (hθ : ∀ r, ι (θR r) = θ (ι r)) (δ : R)
    {S : Subgroup ι.range} (q : ι.range ⧸ S) (x : G) :
    twConj θ ((q.out : G)⁻¹ * x) (ι δ) = twConj θ x (ι (orbPt ι θR δ q)) := by
  rw [← map_repR ι q, ← map_inv, twConj_map_mul ι θ θR hθ]
  rfl
end GlobalTheory.CompanionTheory.TwUnfold
