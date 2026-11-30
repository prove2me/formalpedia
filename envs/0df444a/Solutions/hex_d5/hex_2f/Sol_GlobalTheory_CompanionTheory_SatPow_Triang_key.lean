-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.Triang.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:36.673313+00:00
-- url     : https://prove2.me/submissions/21e4417e-461d-4735-b9f8-35d9a6ee43de

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
import Theorems.hex_dc.hex_b6.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_ord_mul
import Theorems.hex_8c.hex_4d.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_ord_prod
import Theorems.hex_40.hex_35.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_ord_nonneg
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_ord_eq_zero
import Theorems.hex_17.hex_0e.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_v_eq_one_of_ord
import Theorems.hex_ed.hex_33.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_minor_le
import Theorems.hex_a9.hex_f2.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_minor_diag
import Theorems.hex_d9.hex_f2.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_minor_perm
import Theorems.hex_5f.hex_00.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_up_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow.Triang
theorem _root_.solution {R I B T : Matrix (Fin n) (Fin n) L} {π π' : Equiv.Perm (Fin n)}
    (hR : IwEnt R) (hRd : ∀ i, Valued.v (R i i) = 1) (hI : IwEnt I) (hId : ∀ i, Valued.v (I i i) = 1)
    (hBz : ∀ a, B a a ≠ 0) (hTz : ∀ a, T a a ≠ 0)
    (hdom : ∀ i j, i < j → ordL (T j j) < ordL (T i i))
    (hB : ∀ i j, j < i → B i j = 0)
    (hg : ∀ a c, R (π a) c * T c c = ∑ x, B a x * I (π' x) c) (m : ℕ) :
    ∑ a : Up n m, ordL (T (π' a.1) (π' a.1)) ≤ ∑ a : Up n m, ordL (T (π a.1) (π a.1)) ∧
    (∑ a : Up n m, ordL (T (π' a.1) (π' a.1)) = ∑ a : Up n m, ordL (T (π a.1) (π a.1)) →
      (∀ x : Up n m, ∃ y : Up n m, π y.1 = π' x.1) ∧
        ∑ a : Up n m, ordL (B a.1 a.1) = ∑ a : Up n m, ordL (T (π a.1) (π a.1))) := by
  have hf : Function.Injective (fun a : Up n m => π a.1) := fun a b e =>
    Subtype.ext (π.injective e)
  have hf' : Function.Injective (fun a : Up n m => π' a.1) := fun a b e =>
    Subtype.ext (π'.injective e)
  have h1 := up_det hB hg m (fun a : Up n m => π' a.1)
  have h2 := up_det hB hg m (fun a : Up n m => π a.1)
  have d1 := minor_diag hI hId hf'
  have d2 := minor_diag hR hRd hf
  have l1 := minor_le hR (fun a : Up n m => π a.1) (fun a : Up n m => π' a.1)
  have l2 := minor_le hI (fun a : Up n m => π' a.1) (fun a : Up n m => π a.1)
  set mm := (R.submatrix (fun a : Up n m => π a.1) (fun a : Up n m => π' a.1)).det with hmm
  set e := (I.submatrix (fun a : Up n m => π' a.1) (fun a : Up n m => π a.1)).det with he
  set D1 := (I.submatrix (fun a : Up n m => π' a.1) (fun a : Up n m => π' a.1)).det with hD1
  set D2 := (R.submatrix (fun a : Up n m => π a.1) (fun a : Up n m => π a.1)).det with hD2
  have nD1 : D1 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [d1]; exact one_ne_zero)
  have nD2 : D2 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [d2]; exact one_ne_zero)
  have nB : (∏ a : Up n m, B a.1 a.1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hBz _
  have nP' : (∏ a : Up n m, T (π' a.1) (π' a.1)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hTz _
  have nP : (∏ a : Up n m, T (π a.1) (π a.1)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hTz _
  have nm : mm ≠ 0 := left_ne_zero_of_mul (h1 ▸ mul_ne_zero nB nD1)
  have ne : e ≠ 0 := right_ne_zero_of_mul (h2 ▸ mul_ne_zero nD2 nP)
  have o1 := congrArg ordL h1
  have o2 := congrArg ordL h2
  rw [ord_mul nm nP', ord_mul nB nD1, ord_eq_zero nD1 d1, ord_prod _ _ fun a _ => hTz _,
    ord_prod _ _ fun a _ => hBz _] at o1
  rw [ord_mul nD2 nP, ord_mul nB ne, ord_eq_zero nD2 d2, ord_prod _ _ fun a _ => hTz _,
    ord_prod _ _ fun a _ => hBz _] at o2
  have pm := ord_nonneg nm l1
  have pe := ord_nonneg ne l2
  refine ⟨by omega, fun heq => ?_⟩
  have zm : ordL mm = 0 := by omega
  have ze : ordL e = 0 := by omega
  refine ⟨?_, by omega⟩
  obtain ⟨s, hs⟩ := minor_perm hR (fun a : Up n m => π a.1) (fun a : Up n m => π' a.1)
    (v_eq_one_of_ord nm zm)
  have hle : ∀ x : Up n m, ordL (T (π' x.1) (π' x.1)) ≤ ordL (T (π (s x).1) (π (s x).1)) := fun x => by
    rcases (hs x).lt_or_eq with h | h
    · exact (hdom _ _ h).le
    · have h' : π (s x).1 = π' x.1 := h
      rw [h']
  have hsum : ∑ x : Up n m, ordL (T (π' x.1) (π' x.1)) =
      ∑ x : Up n m, ordL (T (π (s x).1) (π (s x).1)) := by
    rw [heq]
    exact (Equiv.sum_comp s (fun a : Up n m => ordL (T (π a.1) (π a.1)))).symm
  have hall := (Finset.sum_eq_sum_iff_of_le fun x _ => hle x).1 hsum
  intro x
  refine ⟨s x, ?_⟩
  rcases (hs x).lt_or_eq with h | h
  · exact absurd (hall x (Finset.mem_univ x)) (hdom _ _ h).ne
  · exact h
end GlobalTheory.CompanionTheory.SatPow.Triang
