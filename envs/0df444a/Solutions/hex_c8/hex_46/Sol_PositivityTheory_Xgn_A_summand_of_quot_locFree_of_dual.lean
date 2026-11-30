-- Prove2me | solution 1 for PositivityTheory.Xgn.A_summand_of_quot.locFree_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:31:06.237872+00:00
-- url     : https://prove2.me/submissions/f9020657-0f46-487f-bea9-735c7d685a30

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Theorems.hex_48.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_finite_projective
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_isBaseChange
import Theorems.hex_64.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_locFree_of_projective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace PositivityTheory.Xgn.A_summand_of_quot
theorem _root_.solution {ι : Type} [Fintype ι] {r : ℕ} {L : AddSubgroup E}
    (hL : ∀ a ∈ R, ∀ e ∈ L, a • e ∈ L) (hr : Module.finrank Ω E = r)
    (φ : ι → Module.Dual Ω E) (v : ι → E) (hvL : ∀ i, v i ∈ L) (hφ : ∀ i, ∀ e ∈ L, φ i e ∈ R)
    (hv : ∀ e, ∑ i, φ i e • v i = e) : LocFree R r L := by
  have h1 := LocFreeProj.finite_projective (L := toSub R L hL) φ (fun i => ⟨v i, hvL i⟩) hφ hv
  have h2 := LocFreeProj.isBaseChange (L := toSub R L hL) φ (fun i => ⟨v i, hvL i⟩) hφ hv
  exact LocFreeProj.locFree_of_projective R r (toSub R L hL) h1.1 h1.2 hr h2
end PositivityTheory.Xgn.A_summand_of_quot
