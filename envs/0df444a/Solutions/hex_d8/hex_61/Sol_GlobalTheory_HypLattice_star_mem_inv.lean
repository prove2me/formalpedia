-- Prove2me | solution 1 for GlobalTheory.HypLattice.star_mem_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:13.313535+00:00
-- url     : https://prove2.me/submissions/dd054039-19f5-411d-9622-43d0bc63c9e0

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_HypLattice_star_mem_int
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_HypLattice_mem_one_iff_range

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
namespace GlobalTheory.HypLattice
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} (h0 : I ≠ 0) (hI : ∀ x ∈ I, star x ∈ I) :
    ∀ x ∈ I⁻¹, star x ∈ I⁻¹ := by
  intro x hx
  rw [FractionalIdeal.mem_inv_iff h0] at *
  intro y hy
  have := star_mem_int (mem_one_iff_range.1 (hx _ (hI y hy)))
  rw [star_mul', star_star] at this
  exact mem_one_iff_range.2 this
end GlobalTheory.HypLattice
