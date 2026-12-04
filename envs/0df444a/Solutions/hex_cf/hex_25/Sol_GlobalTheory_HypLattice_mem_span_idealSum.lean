-- Prove2me | solution 1 for GlobalTheory.HypLattice.mem_span_idealSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:12.452321+00:00
-- url     : https://prove2.me/submissions/f5a1867a-07d0-4c11-9a28-ff0cd9de2eab

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_91.hex_97.Thm_GlobalTheory_HypLattice_smul_mem_idealSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Y : HSpace E} {ρ : ℕ}
namespace GlobalTheory.HypLattice
theorem _root_.solution (v : Fin ρ → Y.V) {J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E} (hJ : ∀ i, J i ≠ 0) (i : Fin ρ) :
    v i ∈ Submodule.span E (idealSum Y v J : Set Y.V) := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ J i, a ≠ 0 := by
    by_contra h
    push Not at h
    exact hJ i (FractionalIdeal.eq_zero_iff.2 h)
  have := Submodule.smul_mem _ a⁻¹ (Submodule.subset_span (R := E) (smul_mem_idealSum v i ha))
  rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
end GlobalTheory.HypLattice
