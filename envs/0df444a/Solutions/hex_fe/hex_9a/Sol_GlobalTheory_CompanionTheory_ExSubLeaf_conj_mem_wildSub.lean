-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ExSubLeaf.conj_mem_wildSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:58.296484+00:00
-- url     : https://prove2.me/submissions/758605cb-68f0-4bea-bab3-289c815a7c82

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExSubLeaf
namespace GlobalTheory.CompanionTheory.ExSubLeaf
theorem _root_.solution {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    {A : ValuationSubring Ω} {g σ : G E Ω} (hg : g ∈ Dec (F := E) A) (hσ : σ ∈ wildSub (E := E) A) :
    g * σ * g⁻¹ ∈ wildSub (E := E) A := by
  intro y hy
  have hu : (g⁻¹ : G E Ω) y ≠ 0 := (_root_.map_ne_zero _).mpr hy
  have e : (g * σ * g⁻¹) y / y - 1 = g (σ ((g⁻¹ : G E Ω) y) / (g⁻¹ : G E Ω) y - 1) := by
    rw [map_sub, map_div₀, map_one, mul_inv_apply]
    rfl
  rw [e, valuation_apply_lt_one_iff hg]
  exact hσ _ hu
end GlobalTheory.CompanionTheory.ExSubLeaf
