-- Prove2me | solution 1 for MohP3.Palomar.formalLocal_setTheoretic_completeIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:50:34.021663+00:00
-- url     : https://prove2.me/submissions/a8639243-6452-4e8d-a925-057d5c279761

module
public import Definitions.hex_b3.hex_cd.Def_MohP3
public import Definitions.hex_8f.hex_58.Def_MohP3_Solution
public import Theorems.hex_b8.hex_f9.Thm_MohP3_FormalLocal_arithRank_Pk
public import Theorems.hex_84.hex_ca.Thm_MohP3_FormalLocal_chiS_X0
public import Theorems.hex_d5.hex_20.Thm_MohP3_FormalLocal_chiS_X1
public import Theorems.hex_b5.hex_22.Thm_MohP3_FormalLocal_height_Pk
public import Theorems.hex_93.hex_da.Thm_MohP3_FormalLocal_ker_psi
public import Theorems.hex_df.hex_17.Thm_MohP3_FormalLocal_radical_Qk_eq_Pk
public import Theorems.hex_8d.hex_e9.Thm_MohP3_HilbertBurch_rowMap_apply
public import Theorems.hex_ba.hex_10.Thm_MohP3_Summary_arithRank_Pk
public import Theorems.hex_4a.hex_36.Thm_MohP3_Summary_height_Pk
public import Theorems.hex_41.hex_57.Thm_MohP3_Summary_ker_psi
public import Theorems.hex_93.hex_5b.Thm_MohP3_Wt_dd_apply_one
public import Theorems.hex_e0.hex_d2.Thm_MohP3_Wt_dd_apply_two
public import Theorems.hex_69.hex_c0.Thm_MohP3_Wt_dd_apply_zero
public import Theorems.hex_21.hex_50.Thm_MohP3_Wt_wt_dd
public import Theorems.hex_eb.hex_04.Thm_MohP3_iotaK_C
public import Theorems.hex_ca.hex_be.Thm_MohP3_iotaK_X
public import Theorems.hex_fa.hex_a7.Thm_MohP3_iota_C
public import Theorems.hex_0e.hex_3f.Thm_MohP3_iota_X
public import Theorems.hex_53.hex_c0.Thm_MohP3_iota_ofNat
public import Theorems.hex_16.hex_a8.Thm_MohP3_rho_C
public import Theorems.hex_9e.hex_24.Thm_MohP3_rho_k_C
public import Theorems.hex_69.hex_0c.Thm_MohP3_rho_k_xk
public import Theorems.hex_ab.hex_4a.Thm_MohP3_rho_k_yk
public import Theorems.hex_bf.hex_b4.Thm_MohP3_rho_k_zk
public import Theorems.hex_d6.hex_c4.Thm_MohP3_rho_x
public import Theorems.hex_32.hex_0d.Thm_MohP3_rho_y
public import Theorems.hex_23.hex_3e.Thm_MohP3_rho_z
public import Theorems.hex_45.hex_49.Thm_MohP3_sigmaK_xk
public import Theorems.hex_da.hex_36.Thm_MohP3_sigmaK_yk
public import Theorems.hex_b7.hex_e6.Thm_MohP3_sigmaK_zk
public import Theorems.hex_a4.hex_37.Thm_MohP3_sigma_x
public import Theorems.hex_7e.hex_c3.Thm_MohP3_sigma_y
public import Theorems.hex_b5.hex_28.Thm_MohP3_sigma_z
attribute [local simp] MohP3.FormalLocal.chiS_X0
attribute [local simp] MohP3.FormalLocal.chiS_X1
attribute [local simp] MohP3.HilbertBurch.rowMap_apply
attribute [local simp] MohP3.Wt.dd_apply_one
attribute [local simp] MohP3.Wt.dd_apply_two
attribute [local simp] MohP3.Wt.dd_apply_zero
attribute [local simp] MohP3.Wt.wt_dd
attribute [local simp] MohP3.iotaK_C
attribute [local simp] MohP3.iotaK_X
attribute [local simp] MohP3.iota_C
attribute [local simp] MohP3.iota_X
attribute [local simp] MohP3.iota_ofNat
attribute [local simp] MohP3.rho_C
attribute [local simp] MohP3.rho_k_C
attribute [local simp] MohP3.rho_k_xk
attribute [local simp] MohP3.rho_k_yk
attribute [local simp] MohP3.rho_k_zk
attribute [local simp] MohP3.rho_x
attribute [local simp] MohP3.rho_y
attribute [local simp] MohP3.rho_z
attribute [local simp] MohP3.sigmaK_xk
attribute [local simp] MohP3.sigmaK_yk
attribute [local simp] MohP3.sigmaK_zk
attribute [local simp] MohP3.sigma_x
attribute [local simp] MohP3.sigma_y
attribute [local simp] MohP3.sigma_z



set_option autoImplicit true
@[expose] public section
public section
open MohP3 MohP3.Palomar
namespace MohP3.Palomar
theorem _root_.solution
    (k : Type*) [Field k] [CharZero k] :
    let R := MvPowerSeries (Fin 3) k
    let x : R := MvPowerSeries.X 0
    let y : R := MvPowerSeries.X 1
    let z : R := MvPowerSeries.X 2
    let f1 := x^4 - x^2*y^4*z^3 - 2*x*y^6*z^2 - 4*x*y*z - 3*y^3*z^5 + 3*y^3
    let f2 := x^3*y - x*y^5*z^3 - 3*x*z^2 - 2*y^7*z^2 + 2*y^2*z
    let f3 := 2*x^3*z - 3*x^2*y^2 - 2*x*y^4*z^4 - y^6*z^3 + y*z^2
    let f4 := x^2*y*z - 2*x*y^3 - y^5*z^4 + z^3
    let ell := 64*x^4*y*z^2 - 40*x^3*y^3*z + 72*x*y^2*z^3 - 81*y^4*z^2
    let kappa := -40*x^3*y^2*z^2 + 25*x^2*y^4*z + 36*y^3*z^3
    let H1 := 81*f4 - 24*x*f1 + ell*f3
    let H2 := -12*y*f1 + 27*x*f2 + kappa*f3
    let P : Ideal R := Ideal.span ({f1, f2, f3, f4} : Set R)
    let Q : Ideal R := Ideal.span ({H1, H2} : Set R)
    let aa : Fin 3 → PowerSeries k :=
      ![PowerSeries.X^6 + PowerSeries.X^31, PowerSeries.X^8, PowerSeries.X^10]
    let haa : MvPowerSeries.HasSubst aa := by
      apply MvPowerSeries.hasSubst_of_constantCoeff_zero
      intro i
      have hX : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) = 0 :=
        PowerSeries.constantCoeff_X
      fin_cases i <;> simp [aa, hX]
    let psi : R →ₐ[k] PowerSeries k := MvPowerSeries.substAlgHom haa
    RingHom.ker psi = P ∧
    Q.radical = P ∧
    P.height = 2 ∧
    (⨅ s ∈ {s : Finset R | (Ideal.span (s : Set R)).radical = P.radical},
      (s.card : ℕ∞)) = 2 := by
  change RingHom.ker (FormalLocal.psi k) = FormalLocal.Pk k ∧
    (FormalLocal.Qk k).radical = FormalLocal.Pk k ∧
    (FormalLocal.Pk k).height = 2 ∧
    arithRank (FormalLocal.Pk k) = 2
  exact ⟨FormalLocal.ker_psi k, FormalLocal.radical_Qk_eq_Pk k,
    FormalLocal.height_Pk k, FormalLocal.arithRank_Pk k⟩
end MohP3.Palomar
