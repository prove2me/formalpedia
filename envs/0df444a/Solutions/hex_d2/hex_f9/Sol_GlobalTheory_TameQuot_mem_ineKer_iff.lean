-- Prove2me | solution 1 for GlobalTheory.TameQuot.mem_ineKer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:18.098984+00:00
-- url     : https://prove2.me/submissions/f0279097-2a1d-4658-a819-976cae32d77e

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_TameQuot_eq_one_iff_mem_ineKer
import Theorems.hex_a4.hex_15.Thm_GlobalTheory_TameQuot_ineKer_le_Ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) (σ : G F Ω) :
    σ ∈ ineKer F A l ↔ σ ∈ Ine (F := F) A ∧ kummer l (unifUnit v) σ = 0 := by
  obtain ⟨tc, ts⟩ := isTameChar_tameL hA hl
  have hk := eq_one_iff_mem_ineKer F Ω l A v hA hl _ tc ts
  exact ⟨fun h => ⟨ineKer_le_Ine A l h,
      congrArg Multiplicative.toAdd ((hk ⟨σ, ineKer_le_Ine A l h⟩).2 h)⟩,
      fun h => (hk ⟨σ, h.1⟩).1 (congrArg Multiplicative.ofAdd h.2)⟩
end GlobalTheory.TameQuot
