-- Prove2me | solution 1 for MohP3.RepP_mul_zk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:32:13.636642+00:00
-- url     : https://prove2.me/submissions/f81df831-45d4-4623-8ad0-039f62fe1c0c

module
public import Definitions.hex_2b.hex_56.Def_MohP3_GenClosure
public import Definitions.hex_af.hex_42.Def_MohP3_IndependenceK
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Theorems.hex_9e.hex_24.Thm_MohP3_rho_k_C
public import Theorems.hex_69.hex_0c.Thm_MohP3_rho_k_xk
public import Theorems.hex_ab.hex_4a.Thm_MohP3_rho_k_yk
public import Theorems.hex_bf.hex_b4.Thm_MohP3_rho_k_zk
public import Theorems.hex_ca.hex_be.Thm_MohP3_iotaK_X
public import Theorems.hex_eb.hex_04.Thm_MohP3_iotaK_C
public import Theorems.hex_1e.hex_0a.Thm_MohP3_key_z_divK
public import Theorems.hex_61.hex_3c.Thm_MohP3_iotaK_qzPoly
attribute [local simp] MohP3.rho_k_C
attribute [local simp] MohP3.rho_k_xk
attribute [local simp] MohP3.rho_k_yk
attribute [local simp] MohP3.rho_k_zk
attribute [local simp] MohP3.iotaK_X
attribute [local simp] MohP3.iotaK_C

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
variable (k : Type*) [Field k] [CharZero k]
namespace MohP3
theorem _root_.solution {g : Rk k} (h : RepP k g) : RepP k (zk k * g) := by
  obtain ⟨p, c, hp⟩ := h
  refine ⟨fun j => Polynomial.C ((18 : k)⁻¹) * ∑ i, p i * qzPoly k i j,
    fun j => zk k * c j + MvPolynomial.C ((18 : k)⁻¹) *
      ∑ i, iotaK k (p i) * Gen.wzA (xk k) (yk k) (zk k) i j, ?_⟩
  have hp' : ∀ j : Fin 8, iotaK k (Polynomial.C ((18 : k)⁻¹) * ∑ i, p i * qzPoly k i j) =
      MvPolynomial.C ((18 : k)⁻¹) * ∑ i, iotaK k (p i) * Gen.qzA (yk k) i j := by
    intro j
    rw [map_mul, iotaK_C, map_sum]
    simp only [map_mul, iotaK_qzPoly]
  simp only [hp']
  have e0 := key_z_divK k 0
  have e1 := key_z_divK k 1
  have e2 := key_z_divK k 2
  have e3 := key_z_divK k 3
  have e4 := key_z_divK k 4
  have e5 := key_z_divK k 5
  have e6 := key_z_divK k 6
  have e7 := key_z_divK k 7
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four] at hp e0 e1 e2 e3 e4 e5 e6 e7 ⊢
  linear_combination (zk k) * hp + iotaK k (p 0) * e0 + iotaK k (p 1) * e1 +
    iotaK k (p 2) * e2 + iotaK k (p 3) * e3 + iotaK k (p 4) * e4 + iotaK k (p 5) * e5 +
    iotaK k (p 6) * e6 + iotaK k (p 7) * e7
end MohP3
