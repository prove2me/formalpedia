-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.exists_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:29:32.602861+00:00
-- url     : https://prove2.me/submissions/685d1bc2-2a50-4a82-87a8-370d729f7b3d

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Theorems.hex_cd.hex_9d.Thm_PositivityTheory_HtPt_Rb_mIdeal_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [CharP F p] :
    Nonempty (F →+* R ⧸ mIdeal v R hv) := by
  haveI := mIdeal_isMaximal v R hv
  letI : Field (R ⧸ mIdeal v R hv) := Ideal.Quotient.field _
  haveI : Nontrivial R := hv.nontrivial_iff.mpr inferInstance
  haveI : IsAlgClosed (R ⧸ mIdeal v R hv) := by
    refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
    have hl : P ∈ Polynomial.lifts (Ideal.Quotient.mk (mIdeal v R hv)) :=
      Polynomial.map_surjective _ Ideal.Quotient.mk_surjective P
    obtain ⟨Q, hQ, hdeg, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
    have hd : (Q.map (algebraMap R C)).degree ≠ 0 := by
      rw [hQm.degree_map, hdeg]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    have hint : IsIntegral R z := ⟨Q, hQm, by rw [← Polynomial.eval_map]; exact hz⟩
    obtain ⟨r, rfl⟩ := hv.exists_of_le_one (hv.isIntegral_iff_v_le_one.1 hint)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    have h0 : Q.eval r = 0 := by
      apply hv.hom_inj
      rw [map_zero, ← Polynomial.eval_map_apply]
      exact hz
    rw [← hQ, Polynomial.eval_map_apply, h0, map_zero]
  haveI : CharP (R ⧸ mIdeal v R hv) p := by
    rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (Ideal.Quotient.mk (mIdeal v R hv)),
      Ideal.Quotient.eq_zero_iff_mem, mem_mIdeal]
    simpa using hp
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  letI : Algebra (ZMod p) (R ⧸ mIdeal v R hv) := ZMod.algebra _ p
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := F) (M := R ⧸ mIdeal v R hv)).toRingHom⟩
end PositivityTheory.HtPt.Rb
