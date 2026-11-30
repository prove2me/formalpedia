-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.push_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:07.805745+00:00
-- url     : https://prove2.me/submissions/09f390e8-915a-41bb-9f51-e15cdd69b378

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_17.hex_49.Thm_GlobalTheory_TorsionBoundCompare_qmap_inv
import Theorems.hex_fa.hex_95.Thm_GlobalTheory_TorsionBoundCompare_qpost_HfD
import Theorems.hex_d8.hex_60.Thm_GlobalTheory_TorsionBoundCompare_exists_gen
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
theorem _root_.solution [IsDomain O] [IsFractionRing O LL]
    (hL : L.T = LinearMap.range (Algebra.linearMap O LL)) (Z : LocLat G Qp LL O)
    (h1 : Module.finrank LL Z.V = 1) (hψ : ∀ g x, Z.ρ g x = ((ψ g : LLˣ) : LL) • x)
    {p k : ℕ} {Y : LocLat G Qp LL O} {c : G → ↥Y.L.T} (H : PushInHf PD L p k Y c)
    (f : ↥Y.L.T →ₗ[O] (Z.V ⧸ Z.L.T)) (hf : ∀ g y, f (actT Y.L g y) = actD Z.L g (f y)) :
    (fun g => ((p : O) ^ k) • f (c g)) ∈ HfD PD Z.L := by
  obtain ⟨t, ht, hg⟩ := exists_gen Z h1
  obtain ⟨F, F', e1, -, -⟩ := exists_iso L hL Z h1 hψ t ht hg
  have h2 := qpost_HfD PD F' _
    (H (qmap F ∘ₗ f) fun g y => (congrArg (qmap F) (hf g y)).trans (qmap_act F g _))
  have h3 : qpost F' (fun g => (qmap F ∘ₗ f) (c g)) = fun g => f (c g) :=
    funext fun g => qmap_inv e1 _
  rw [map_smul, h3] at h2
  exact h2
end GlobalTheory.TorsionBoundCompare
