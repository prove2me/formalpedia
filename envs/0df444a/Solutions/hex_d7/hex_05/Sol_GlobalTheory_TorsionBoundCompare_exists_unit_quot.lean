-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.exists_unit_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:39.264525+00:00
-- url     : https://prove2.me/submissions/dfcbd609-1825-4c72-8a37-c91f57d4af45

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_TorsionBoundCompare_exists_iso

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
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {ψ : G →* LLˣ} (L : Lattice (O := O) (charRep ψ))
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (L : Lattice (O := O) (charRep (1 : G →* LLˣ)))
    (hL : L.T = LinearMap.range (Algebra.linearMap O LL)) {Y Yt Z : LocLat G Qp LL O}
    {ι : LatHom Y.L Yt.L} {π : LatHom Yt.L Z.L} (hs : IsSESLat (Qp := Qp) ι π)
    (h1 : Module.finrank LL Z.V = 1) (hZ : ∀ g x, Z.ρ g x = x) {x : Yt.V} (hx : x ∈ Yt.L.T)
    (hg : ∀ z ∈ Z.L.T, ∃ a : O, z = a • π.f x) :
    ∃ π' : LatHom Yt.L L, IsSESLat (Qp := Qp) ι π' ∧ π'.f x = 1 := by
  obtain ⟨A, A', a1, a2, a3⟩ := exists_iso L hL Z h1
    (fun g x => (hZ g x).trans (one_smul _ x).symm) (π.f x) (π.T_le x hx) hg
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  refine ⟨⟨A.f ∘ₗ π.f, fun g y => (congrArg A.f (π.equiv g y)).trans (A.equiv g _),
    A.cont.comp π.cont, fun y hy => A.T_le _ (π.T_le y hy)⟩,
    ⟨s1, (Function.RightInverse.surjective a2).comp s2, fun y hy => ?_, fun y => ?_, s5⟩, a3⟩
  · obtain ⟨z, hz, hz'⟩ := s3 _ (A'.T_le y hy)
    exact ⟨z, hz, (congrArg A.f hz').trans (a2 y)⟩
  · exact ((map_eq_zero_iff A.f (Function.LeftInverse.injective a1))).trans (s4 y)
end GlobalTheory.TorsionBoundCompare
