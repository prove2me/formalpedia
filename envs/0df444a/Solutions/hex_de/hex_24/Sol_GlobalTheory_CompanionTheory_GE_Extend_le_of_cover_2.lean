-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Extend.le_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:47:13.61348+00:00
-- url     : https://prove2.me/submissions/4d0c5486-44a1-40f8-b5bd-b7038b0f977b

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Theorems.hex_50.hex_85.Thm_GlobalTheory_CompanionTheory_GE_le_of_secs_subset_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution {X : Scheme.{0}} (O : X.Opens) {Z : Set X} (hZ : IsClosed Z)
    (hZO : Z ⊆ (O : Set X)) {P : X.Modules} [P.IsQuasicoherent] (S S' : Subobject P)
    (hS : (S : X.Modules).IsQuasicoherent) (hS' : (S' : X.Modules).IsQuasicoherent)
    (h1 : ∀ W : (O : Scheme.{0}).Opens, IsAffineOpen W → secs S (O.ι ''ᵁ W) ⊆ secs S' (O.ι ''ᵁ W))
    (h2 : ∀ U : X.Opens, IsAffineOpen U → Disjoint (U : Set X) Z → secs S U ⊆ secs S' U) :
    S ≤ S' := by
  let V : (O : Scheme.{0}).affineOpens ⊕ {U : X.affineOpens // Disjoint ((U : X.Opens) : Set X) Z} →
      X.Opens := Sum.elim (fun W => O.ι ''ᵁ (W : (O : Scheme.{0}).Opens)) (fun U => (U.1 : X.Opens))
  refine le_of_secs_subset_cover S S' hS hS' V ?_ ?_ ?_
  · rintro (W | U)
    · exact W.2.image_of_isOpenImmersion O.ι
    · exact U.1.2
  · rw [eq_top_iff]
    intro x _
    by_cases hx : x ∈ (O : Set X)
    · rw [← Scheme.Opens.range_ι] at hx
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
        (O : Scheme.{0}).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨Sum.inl ⟨W, hW⟩, ⟨y, hyW, rfl⟩⟩
    · have hxZ : x ∈ Zᶜ := fun h => hx (hZO h)
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUZ⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hxZ hZ.isOpen_compl
      exact TopologicalSpace.Opens.mem_iSup.2
        ⟨Sum.inr ⟨⟨U, hU⟩, Set.subset_compl_iff_disjoint_right.1 hUZ⟩, hxU⟩
  · rintro (W | U)
    · exact h1 W.1 W.2
    · exact h2 U.1.1 U.1.2 U.2
end GlobalTheory.CompanionTheory.GE.Extend
