-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.false_of_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:12.805662+00:00
-- url     : https://prove2.me/submissions/99d0aca9-295e-4740-a233-9bcfcc0c7036

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Theorems.hex_31.hex_89.Thm_GlobalTheory_FactorCertificate_monicOf_coeff
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_FactorCertificate_ringHom_eqn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {R k : Type} [CommRing R] [CommRing k] [Nontrivial k] (Ψ : R[X][X])
    (a b m : ℕ)
    (h : (1 : MvPolynomial (Unk a b m) R) ∈ Ideal.span (Set.range (eqn Ψ a b m)))
    (φ : R →+* k) (A B : k[X][X]) (hA : A.Monic) (hB : B.Monic) (ha : A.natDegree = a)
    (hb : B.natDegree = b) (hAm : ∀ i, (A.coeff i).natDegree ≤ m)
    (hBm : ∀ i, (B.coeff i).natDegree ≤ m) (hAB : A * B = Ψ.map (mapRingHom φ)) : False := by
  let x : Unk a b m → k :=
    Sum.elim (fun y => (A.coeff y.1).coeff y.2) (fun y => (B.coeff y.1).coeff y.2)
  let g : MvPolynomial (Unk a b m) R →+* k := MvPolynomial.eval₂Hom φ x
  have hc : g.comp MvPolynomial.C = φ := by
    ext; simp [g]
  have hle : Ideal.span (Set.range (eqn Ψ a b m)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro _ ⟨p, rfl⟩
    have e1 : (fun y => g (MvPolynomial.X (Sum.inl y))) =
        fun y : Fin a × Fin (m + 1) => (A.coeff y.1).coeff y.2 := by
      funext y; simp [g, x]
    have e2 : (fun y => g (MvPolynomial.X (Sum.inr y))) =
        fun y : Fin b × Fin (m + 1) => (B.coeff y.1).coeff y.2 := by
      funext y; simp [g, x]
    change g _ = 0
    rw [ringHom_eqn, hc, e1, e2, monicOf_coeff A hA ha hAm, monicOf_coeff B hB hb hBm, hAB,
      sub_self, coeff_zero, coeff_zero]
  have := hle h
  rw [RingHom.mem_ker, map_one] at this
  exact one_ne_zero this
end GlobalTheory.FactorCertificate
