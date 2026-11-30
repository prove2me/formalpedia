-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.inh_af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:48:15.61206+00:00
-- url     : https://prove2.me/submissions/317d88e6-7464-4d55-9df1-7a02d9fb7193

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj
import Theorems.hex_c9.hex_70.Thm_PositivityTheory_HtPt_Ri_tight_of
import Theorems.hex_ed.hex_98.Thm_PositivityTheory_HtPt_Ri_card_addChar
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_b8.hex_c3.Thm_ReciprocityTheory_PGsh_Up_U3_val_prim_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → (∃ AA : HopfOrder (C := C) R (ZMod p), AA.carrier = intFun R (ZMod p) ∧ FStable (ZMod p) AA.carrier ∧ IsTight v p AA.carrier ∧ ∀ K, GenAF p AA.carrier K) ∧ (∃ AA : HopfOrder (C := C) R (ZMod p), AA.carrier = Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x) ∧ AA.carrier ≠ intFun R (ZMod p) ∧ FStable (ZMod p) AA.carrier ∧ IsTight v p AA.carrier ∧ ∀ K, GenAF p AA.carrier K) := by
  intro p hp C _ _ _ v R _ _ hv hpv
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  constructor
  · have hc : (constOrder (C := C) (R := R) (N := ZMod p)).carrier = intFun R (ZMod p) := by
      refine le_antisymm constOrder.le_int fun f hf => ?_
      choose r hr using hf
      have : f = ∑ a, r a • (Pi.single a (1 : C) : ZMod p → C) := by
        funext y; simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, hr]
      rw [this]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    refine ⟨constOrder, hc, ?_, tight_of p C v R hv hpv _ ⟨Pi.single 1 (p : C), ?_, by simp, by simp⟩⟩
    · rw [hc]; exact fun a g hg y => hg _
    · rw [hc]
      intro y
      by_cases hy : y = 1
      · exact ⟨p, by simp [hy]⟩
      · exact ⟨0, by simp [hy]⟩
  · have hcard := card_addChar C (ZMod p)
    have : Finite (AddChar (ZMod p) C) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact Fintype.card_ne_zero)
    let e : ZMod p ≃ AddChar (ZMod p) C :=
      (Finite.card_eq.1 (hcard.trans Nat.card_eq_fintype_card.symm)).some.symm
    have hc : (multOrder' v hv e).carrier =
        Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x) := by
      change Submodule.span R _ = _
      rw [← e.surjective.range_comp fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x]
      rfl
    have hmem : ∀ ψ : AddChar (ZMod p) C, (fun x => ψ x) ∈ (multOrder' v hv e).carrier :=
      fun ψ => hc ▸ Submodule.subset_span ⟨ψ, rfl⟩
    have hpow : ∀ ψ : AddChar (ZMod p) C, ψ 1 ^ p = 1 := fun ψ => by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
    refine ⟨multOrder' v hv e, hc, ?_, ?_, tight_of p C v R hv hpv _ ?_⟩
    · intro h
      have key : ∀ g ∈ (multOrder' v hv e).carrier, v (g 1 - g 0) < 1 := by
        intro g hg
        rw [hc] at hg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨ψ, rfl⟩ := hg
          simp only [AddChar.map_zero_eq_one]
          by_cases h1 : ψ 1 = 1
          · simp [h1]
          · have hz : IsPrimitiveRoot (ψ 1) p := by
              have h2 := IsPrimitiveRoot.orderOf (ψ 1)
              rwa [orderOf_eq_prime (hpow ψ) h1] at h2
            have := U3.val_prim_root (v := v) hz
            rw [← this] at hpv
            exact lt_of_not_ge fun hh => absurd hpv (not_lt.2 (one_le_pow₀ hh))
        | zero => simp
        | add f g _ _ hf hg =>
          have : (f + g) 1 - (f + g) 0 = (f 1 - f 0) + (g 1 - g 0) := by
            simp only [Pi.add_apply]; ring
          rw [this]; exact v.map_add_lt hf hg
        | smul r f _ hf =>
          have : (r • f) 1 - (r • f) 0 = algebraMap R C r * (f 1 - f 0) := by
            simp only [Pi.smul_apply, Algebra.smul_def]; ring
          rw [this, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (hv.map_le_one r)) hf
      have := key (Pi.single 1 1) (by
        rw [h]
        intro y
        by_cases hy : y = 1
        · exact ⟨1, by simp [hy]⟩
        · exact ⟨0, by simp [hy]⟩)
      simp at this
    · intro a g hg
      rw [hc] at hg ⊢
      have : Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x) ≤
          (Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : ZMod p) => ψ x)).comap
            (LinearMap.funLeft R C fun x : ZMod p => a • x) := by
        rw [Submodule.span_le]
        rintro _ ⟨ψ, rfl⟩
        exact Submodule.subset_span ⟨ψ.mulShift a, rfl⟩
      exact this hg
    · have : Nontrivial (AddChar (ZMod p) C) := e.symm.nontrivial
      obtain ⟨ψ, hψ⟩ := exists_ne (1 : AddChar (ZMod p) C)
      have h1 : ψ 1 ≠ 1 := by
        intro h
        apply hψ
        ext y
        rw [← ZMod.natCast_zmod_val y, ← nsmul_one, AddChar.map_nsmul_eq_pow, h]
        simp
      refine ⟨∑ i ∈ Finset.range p, (1 - fun x => (ψ ^ i) x), Submodule.sum_mem _ fun i _ =>
        Submodule.sub_mem _ (multOrder' v hv e).one_mem (hmem _), by simp [Finset.sum_apply], ?_⟩
      have e3 := geom_sum_mul (ψ 1) p
      rw [hpow, sub_self, mul_eq_zero] at e3
      simp [Finset.sum_apply, Finset.sum_sub_distrib, AddChar.pow_apply,
        e3.resolve_right (sub_ne_zero.2 h1)]
end PositivityTheory.HtPt.Ri
