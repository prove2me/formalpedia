-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_dId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:58:10.076463+00:00
-- url     : https://prove2.me/submissions/8a539633-84b8-442f-aece-f8b60892f5d5

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_7a.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_annSub
import Theorems.hex_77.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_linMap_apply
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_first_lattice_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (D : LieLatticeData C F n Sg r s) (p : ℕ) (χ : F → C) (i : Fin n) (c : C) :
    c ∈ D.dId RC p χ i ↔ ∃ l : Fin n → C,
      (∃ m ∈ D.M, ∀ x, (∑ j, l j * χ (x j)) - m x ∈ pInt (C := C) RC p) ∧
      (∀ j : Fin n, (j : ℕ) < (i : ℕ) → l j = 0) ∧ l i = c := by
  unfold LieLatticeData.dId LieLatticeData.af
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨l, ?_, (mem_annSub _ _).1 h2, rfl⟩
    obtain ⟨m, hm, h⟩ := (mem_first_lattice_iff RC D p _).1 h1
    exact ⟨m, hm, fun x => by simpa [linMap_apply] using h x⟩
  · rintro ⟨l, ⟨m, hm, h⟩, h2, rfl⟩
    refine ⟨l, ⟨?_, (mem_annSub _ _).2 h2⟩, rfl⟩
    exact (mem_first_lattice_iff RC D p _).2 ⟨m, hm, fun x => by simpa [linMap_apply] using h x⟩
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
