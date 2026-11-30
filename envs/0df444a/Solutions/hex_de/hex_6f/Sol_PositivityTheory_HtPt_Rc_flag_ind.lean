-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.flag_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:37:49.745486+00:00
-- url     : https://prove2.me/submissions/81aa6170-9d60-4b5c-8b6a-fa882cdbdc97

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_dc.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Invres
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_f0.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcFlag
import Theorems.hex_bf.hex_9a.Thm_PositivityTheory_HtPt_Rc_stepOrder_eq
import Theorems.hex_c3.hex_00.Thm_PositivityTheory_HtPt_Rc_span_inj
import Theorems.hex_3d.hex_5b.Thm_PositivityTheory_HtPt_Rc_flagSub_succ
import Theorems.hex_b6.hex_0f.Thm_PositivityTheory_HtPt_Rc_notMem_flagSub
import Theorems.hex_06.hex_6c.Thm_PositivityTheory_HtPt_Rc_colen_trivial
import Theorems.hex_bb.hex_92.Thm_PositivityTheory_HtPt_Rc_colen_ses
import Theorems.hex_91.hex_96.Thm_PositivityTheory_HtPt_Rc_exists_quo
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_d3.hex_4d.Thm_ReciprocityTheory_PGsh_Up_hasColen_of_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
variable {N Q : Type} [AddCommGroup N] [AddCommGroup Q] [Module F N] [Module F Q]
variable {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution [IsAlgClosed C] [CharZero C] (hv : v.Integers R) [Fintype F] [DecidableEq F]
    [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N) {n : ℕ}
    (b : Module.Basis (Fin n) F N) (cs : Fin n → NNReal)
    (hcs : ∀ i : Fin n, HasColen R v (stepOrder AA.carrier (flagSub b i) (b i)) (cs i)) :
    ∀ (d i : ℕ), i + d = n → ∀ (Q : Type) [AddCommGroup Q] [Module F Q] [Fintype Q]
      [DecidableEq Q] (ψ : N →ₗ[F] Q), Function.Surjective ψ → LinearMap.ker ψ = flagSub b i →
      ∀ c, HasColen R v (AA.carrier.comap (LinearMap.funLeft R C ψ)) c →
        c ^ Fintype.card F =
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ (j : ℕ)), cs j) ^ Fintype.card Q := by
  classical
  intro d
  induction d with
  | zero =>
    intro i hi Q _ _ _ _ ψ hψ hker c hc
    rw [Nat.add_zero] at hi
    have htop : LinearMap.ker ψ = ⊤ := by
      rw [hker, hi]
      unfold flagSub
      have hu : {j : Fin n | (j : ℕ) < n} = Set.univ := by
        ext j
        simp [j.isLt]
      rw [hu, Set.image_univ, b.span_eq]
    haveI : Subsingleton Q := by
      constructor
      intro x y
      obtain ⟨x', rfl⟩ := hψ x
      obtain ⟨y', rfl⟩ := hψ y
      have hx : x' ∈ LinearMap.ker ψ := by
        rw [htop]
        trivial
      have hy : y' ∈ LinearMap.ker ψ := by
        rw [htop]
        trivial
      rw [LinearMap.mem_ker] at hx hy
      rw [hx, hy]
    obtain ⟨AQ, hAQ⟩ := exists_quo hv AA ψ.toAddMonoidHom hψ
    have hc1 : c = 1 := colen_trivial hv AQ c (by rw [hAQ]; exact hc)
    have he : Finset.univ.filter (fun j : Fin n => i ≤ (j : ℕ)) = ∅ := by
      ext j
      have := j.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hc1, he, Finset.prod_empty, one_pow, one_pow]
  | succ d ih =>
    intro i hi Q _ _ _ _ ψ hψ hker c hc
    have hin : i < n := by omega
    let ii : Fin n := ⟨i, hin⟩
    have hii : (ii : ℕ) = i := rfl
    have hbi : ψ (b ii) ≠ 0 := by
      intro h0
      apply notMem_flagSub b ii
      rw [hii, ← hker]
      exact h0
    let L : Submodule F Q := Submodule.span F {ψ (b ii)}
    haveI : Fintype (Q ⧸ L) := Fintype.ofFinite _
    let ψ' : N →ₗ[F] Q ⧸ L := L.mkQ.comp ψ
    have hψ' : Function.Surjective ψ' := L.mkQ_surjective.comp hψ
    have hker' : LinearMap.ker ψ' = flagSub b (i + 1) := by
      rw [LinearMap.ker_comp, L.ker_mkQ]
      have hL : L = Submodule.map ψ (Submodule.span F {b ii}) := by
        rw [Submodule.map_span, Set.image_singleton]
      rw [hL, Submodule.comap_map_eq, hker, ← hii, flagSub_succ b ii]
    obtain ⟨AQ, hAQ⟩ := exists_quo hv AA ψ.toAddMonoidHom hψ
    obtain ⟨AQ', hAQ'⟩ := exists_quo hv AA ψ'.toAddMonoidHom hψ'
    obtain ⟨cQ, hcQ⟩ := ReciprocityTheory.PGsh.Up.hasColen_of_lat v AQ'.lat
    rw [hAQ'] at hcQ
    have ih' := ih (i + 1) (by omega) (Q ⧸ L) ψ' hψ' hker' cQ hcQ
    have hst : stepOrder AA.carrier (flagSub b i) (b ii) = (AA.carrier.comap
        (LinearMap.funLeft R C ψ)).map
        (LinearMap.funLeft R C (LinearMap.toSpanSingleton F Q (ψ (b ii)))) := by
      rw [← hker]
      exact stepOrder_eq AA.carrier ψ hψ (b ii)
    have h3 : HasColen R v (stepOrder AA.carrier (flagSub b i) (b ii)) (cs ii) := hcs ii
    rw [hst] at h3
    have hrange : (LinearMap.toSpanSingleton F Q (ψ (b ii))).toAddMonoidHom.range =
        (L.mkQ.toAddMonoidHom).ker := by
      ext x
      simp [L, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    have hses := colen_ses hv AQ (LinearMap.toSpanSingleton F Q (ψ (b ii))).toAddMonoidHom
      (span_inj hbi) L.mkQ.toAddMonoidHom L.mkQ_surjective hrange c cQ (cs ii)
      (by rw [hAQ]; exact hc)
      (by
        have hcm : Submodule.comap (LinearMap.funLeft R C ⇑L.mkQ.toAddMonoidHom) AQ.carrier =
            Submodule.comap (LinearMap.funLeft R C ⇑ψ') AA.carrier := by
          rw [hAQ]
          ext h
          rfl
        rw [hcm]
        exact hcQ)
      (by rw [hAQ]; exact h3)
    have hcard : Fintype.card Q = Fintype.card (Q ⧸ L) * Fintype.card F := by
      have h1 := Submodule.card_eq_card_quotient_mul_card L
      have h2 : Nat.card L = Nat.card F :=
        Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton F Q _ hbi).toEquiv.symm
      rw [h2] at h1
      simp only [Nat.card_eq_fintype_card] at h1
      rw [h1, mul_comm]
    have hprod : ∏ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ (j : ℕ)), cs j =
        cs ii * ∏ j ∈ Finset.univ.filter (fun j : Fin n => i + 1 ≤ (j : ℕ)), cs j := by
      have hs : Finset.univ.filter (fun j : Fin n => i ≤ (j : ℕ)) =
          insert ii (Finset.univ.filter (fun j : Fin n => i + 1 ≤ (j : ℕ))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hii]
        omega
      rw [hs, Finset.prod_insert]
      simp [hii]
    rw [hses, hprod, hcard, ih']
    ring
end PositivityTheory.HtPt.Rc
