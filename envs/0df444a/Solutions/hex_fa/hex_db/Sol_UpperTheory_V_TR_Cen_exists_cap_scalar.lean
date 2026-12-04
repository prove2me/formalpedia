-- Prove2me | solution 1 for UpperTheory.V.TR.Cen.exists_cap_scalar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:11:25.36833+00:00
-- url     : https://prove2.me/submissions/753c82f3-18cc-410b-93f3-ac2ee6fe817d

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_ae.hex_f6.Thm_UpperTheory_V_TR_Cen_exists_scalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
theorem solution (π : CuspSub E a) : ∃ c : InfinitePlace E → ℂ → ℂ, ∀ v u, ∀ φ ∈ π.V, cap v u φ = c v u • φ := by
  have hc : ∀ v u, ∃ c : ℂ, ∀ φ ∈ π.V, cap v u φ = c • φ := fun v u =>
    exists_scalar π (Algebra.subset_adjoin ⟨v, u, rfl⟩)
  choose c hc using hc
  exact ⟨c, hc⟩
