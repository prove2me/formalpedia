-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_first_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:19.021808+00:00
-- url     : https://prove2.me/submissions/4cedd680-14e8-412b-93bf-0c9145eb3b19

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_db.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_stdLat
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_pInt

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
theorem _root_.solution (D : LieLatticeData C F n Sg r s) (p : ℕ) (f : (Fin n → F) → C) :
    f ∈ D.l1 RC p ↔ ∃ m ∈ D.M, ∀ x, f x - m x ∈ pInt (C := C) RC p := by
  unfold LieLatticeData.l1
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    obtain ⟨h, hh, rfl⟩ := hz
    refine ⟨m, hm, fun x => ?_⟩
    rw [mem_pInt]
    refine ⟨⟨h x, (mem_stdLat RC h).1 hh x⟩, ?_⟩
    simp [mul_comm]
  · rintro ⟨m, hm, h⟩
    choose t ht using fun x => (mem_pInt RC p _).1 (h x)
    refine ⟨m, hm, _, ⟨fun x => (t x : C), (mem_stdLat RC _).2 fun x => (t x).2, rfl⟩, ?_⟩
    funext x
    have := ht x
    simp only [Pi.add_apply, DistribMulAction.toAddMonoidHom_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, ← this]; ring
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
