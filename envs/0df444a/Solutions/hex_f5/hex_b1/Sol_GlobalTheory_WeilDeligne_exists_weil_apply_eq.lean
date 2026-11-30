-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.exists_weil_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:22.510815+00:00
-- url     : https://prove2.me/submissions/5cad2633-2e41-49ab-8819-325fd53d8005

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_9f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPowerStatement
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFixingActsAsFrobeniusPowerResidueStatement
import Definitions.hex_f3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroup
import Theorems.hex_df.hex_1b.Thm_GlobalTheory_T_decompositionGroup_acts_residues_frobeniusPower
import Theorems.hex_48.hex_3c.Thm_GlobalTheory_T_exists_fixing_actsAsFrobeniusPowerResidue
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_WeilDeligne_mem_Weil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w),
    ∀ d ∈ Dec (F := E) A, ∀ y : Ω, ∃ τ ∈ Weil h, τ y = d y := by
  intro E Ω _ _ _ _ _ A w h d hd y
  obtain ⟨K, hK, hy, j, hj⟩ := GlobalTheory.T.decompositionGroup_acts_residues_frobeniusPower E Ω A w h d hd y
  obtain ⟨ρ, hρK, hρ⟩ := GlobalTheory.T.exists_fixing_actsAsFrobeniusPowerResidue E Ω A w h K d hd j hj
  refine ⟨d * ρ, (mem_Weil h).2 ⟨j, 0, hρ⟩, ?_⟩
  rw [AlgEquiv.mul_apply, hρK y hy]
end GlobalTheory.WeilDeligne
