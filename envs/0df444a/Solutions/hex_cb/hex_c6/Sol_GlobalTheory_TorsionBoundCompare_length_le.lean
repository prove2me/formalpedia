-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.length_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:48:34.207869+00:00
-- url     : https://prove2.me/submissions/26a234d4-bc44-4b7e-8592-85054e015531

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_d1.hex_6b.Thm_GlobalTheory_TorsionBoundCompare_qpost_inv
import Theorems.hex_fa.hex_95.Thm_GlobalTheory_TorsionBoundCompare_qpost_HfD
import Theorems.hex_86.hex_e0.Thm_GlobalTheory_TorsionBoundCompare_mk_mem_H1fD
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    [Module O V'] [IsScalarTower O LL V'] {ρ' : Representation LL G V'}
    [TopologicalSpace V'] [ContinuousAdd V'] [ContinuousConstSMul LL V']
    {L : Lattice (O := O) ρ} {L' : Lattice (O := O) ρ'}
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution {F : LatHom L L'} {F' : LatHom L' L} (h : ∀ x, F'.f (F.f x) = x) (r : O) :
    Module.length O ↥(Submodule.torsionBy O (DivisibleCohomology L ⧸ divisibleFiniteCohomology PD L) r) ≤
      Module.length O ↥(Submodule.torsionBy O (DivisibleCohomology L' ⧸ divisibleFiniteCohomology PD L') r) := by
  have h1 : ∀ x : DivisibleCohomology L, x ∈ divisibleFiniteCohomology PD L ↔ h1map F x ∈ divisibleFiniteCohomology PD L' := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_mem_H1fD]
    refine Iff.trans ?_ (mk_mem_H1fD PD ((qpost F).restrict (qpost_Z1D F) z)).symm
    refine ⟨qpost_HfD PD F _, fun hz => ?_⟩
    have := qpost_HfD PD F' _ hz
    rwa [LinearMap.restrict_coe_apply, qpost_inv h] at this
  let f : (DivisibleCohomology L ⧸ divisibleFiniteCohomology PD L) →ₗ[O] (DivisibleCohomology L' ⧸ divisibleFiniteCohomology PD L') :=
    Submodule.mapQ _ _ (h1map F) fun x hx => (h1 x).mp hx
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((h1 x).mpr ((Submodule.Quotient.mk_eq_zero _).mp hx))
  refine Module.length_le_of_injective (f.restrict (p := Submodule.torsionBy O _ r)
    (q := Submodule.torsionBy O _ r) fun x hx => ?_) fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))
  rw [Submodule.mem_torsionBy_iff] at hx ⊢
  rw [← map_smul, hx, map_zero]
end GlobalTheory.TorsionBoundCompare
