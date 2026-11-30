-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.isoOfThick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:09.413538+00:00
-- url     : https://prove2.me/submissions/9a0ed6b6-61b2-4a2d-a62f-1fdc9b485561

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
import Theorems.hex_e9.hex_d5.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_exists_nbhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution : IsoOfThick := by
  intro R _ _ I hI X C p hX hp hiso
  haveI := hI
  let Ω : X.left.Opens := ⨆ W : {W : X.left.Opens // IsIso (p.left ∣_ W)}, W.1
  have hΩ : Ω = ⊤ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ Ω := by
      by_contra hall
      push_neg at hall
      exact hne (eq_top_iff.2 fun x _ => hall x)
    have hT : IsClosed (X.hom '' (Ω : Set X.left)ᶜ) :=
      X.hom.isClosedMap _ Ω.isOpen.isClosed_compl
    obtain ⟨m, hmT, hm⟩ : ∃ m : PrimeSpectrum R,
        m ∈ (X.hom '' (Ω : Set X.left)ᶜ : Set (PrimeSpectrum R)) ∧ m.asIdeal.IsMaximal := by
      obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hT
      have hy : X.hom x₀ ∈ PrimeSpectrum.zeroLocus (J : Set R) := by
        rw [← hJ]; exact ⟨x₀, hx₀, rfl⟩
      have hJtop : J ≠ ⊤ := fun h => (X.hom x₀).isPrime.ne_top
        (top_le_iff.mp (h ▸ (PrimeSpectrum.mem_zeroLocus _ _).1 hy))
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJtop
      refine ⟨⟨M, hM.isPrime⟩, ?_, hM⟩
      exact (Set.ext_iff.1 hJ _).2 hJM
    obtain ⟨x, hxZ, rfl⟩ := hmT
    have hIx : I ≤ (X.hom x).asIdeal :=
      (IsAdicComplete.le_jacobson_bot I).trans (sInf_le ⟨bot_le, hm⟩)
    obtain ⟨W, hxW, hW⟩ := exists_nbhd I X C p hiso x hIx
    exact hxZ (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW⟩, hxW⟩)
  have hf : IsIso p.left :=
    IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun W : {W : X.left.Opens // IsIso (p.left ∣_ W)} => W.1) hΩ (fun W => W.2)
  haveI : IsIso ((Over.forget _).map p) := hf
  exact isIso_of_reflects_iso p (Over.forget _)
end GlobalTheory.CompanionTheory.Formal.IsoThick
