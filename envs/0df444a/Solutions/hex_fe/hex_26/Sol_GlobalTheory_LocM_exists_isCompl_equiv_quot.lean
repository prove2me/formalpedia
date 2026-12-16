-- Prove2me | solution 1 for GlobalTheory.LocM.exists_isCompl_equiv_quot
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:24:06.70815+00:00
-- url     : https://prove2.me/submissions/feb889ca-b808-423f-bad0-aca55f03c9c5

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormEqOneAddMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (I : Ideal O)
    (ψ : M →ₗ[O] O ⧸ I) (x : M) (hx : ψ x = 1) (hIx : ∀ r ∈ I, r • x = 0) :
    ∃ l : Submodule O M, (∃ l', IsCompl l l') ∧ Nonempty (l ≃ₗ[O] O ⧸ I) := by
  classical
  let s : (O ⧸ I) →ₗ[O] M := Submodule.liftQ I (LinearMap.toSpanSingleton O M x) (fun r hr => by simpa using hIx r hr)
  have hs : ∀ q, ψ (s q) = q := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    show ψ (s (Submodule.Quotient.mk r)) = _
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, map_smul, hx]
    simp [Algebra.smul_def]
  refine ⟨LinearMap.range s, ⟨_, LinearMap.isCompl_of_proj (f := (s.comp ψ).codRestrict (LinearMap.range s) (fun m => LinearMap.mem_range_self s _)) ?_⟩, ⟨(LinearEquiv.ofLeftInverse (g := ψ) hs).symm⟩⟩
  rintro ⟨_, q, rfl⟩
  apply Subtype.ext
  simp [hs]
