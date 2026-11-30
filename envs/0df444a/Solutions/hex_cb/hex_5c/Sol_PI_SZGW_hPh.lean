-- Prove2me | solution 1 for PI.SZGW.hPh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:27:32.616517+00:00
-- url     : https://prove2.me/submissions/76a1a890-317e-4cc7-8dc1-6f10be3f6e22

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Theorems.hex_05.hex_af.Thm_PI_SZGW_iNeg
import Theorems.hex_d7.hex_35.Thm_PI_BeDiagZp_Asm_ccX
import Theorems.hex_86.hex_0e.Thm_PI_BeDiagZp_Asm_int0
import Theorems.hex_1c.hex_e6.Thm_PI_BeDiagZp_Asm_intX
import Theorems.hex_db.hex_cb.Thm_PI_BeDiagZp_Asm_simeq_congr
import Theorems.hex_33.hex_33.Thm_PI_BeDiagZp_OpsW_substOps_holds
import Theorems.hex_f9.hex_4d.Thm_PI_BeDiagZp_power_series_diagonal_linear
import Theorems.hex_b8.hex_5e.Thm_PI_BeDiagZp_simeq_add
import Theorems.hex_5e.hex_50.Thm_PI_BeDiagZp_simeq_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
  (hex : PowerSeries.constantCoeff ex = 0) (hlex : PowerSeries.subst ex l = PowerSeries.X)
include hex hlex
namespace PI.SZGW
theorem _root_.solution (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hB : Simeq (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0)
    (hphi : Simeq (phAt ph (mulBy l ex (-1) (Xv ())) : MvPowerSeries Unit ℂ_[p]) (phAt ph (Xv ()))) :
    Simeq (phAt ph (Xv ()) : MvPowerSeries Unit ℂ_[p]) 0 := by
  obtain ⟨zMul, -, zOne, -, zTwo, uTwo⟩ := hZC p hp2
  have c0 : MvPowerSeries.constantCoeff (Xv 0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 0
  have c1 : MvPowerSeries.constantCoeff (Xv 1 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := ccX 1
  have ccU : MvPowerSeries.constantCoeff (Xv () : MvPowerSeries Unit ℂ_[p]) = 0 := ccX ()
  have P1 : Simeq (be l ex ph (Xv ()) (mulBy l ex (-1) (Xv ())) : MvPowerSeries Unit ℂ_[p]) 0 := by
    have hs : ∀ i, MvPowerSeries.constantCoeff
        (![(Xv () : MvPowerSeries Unit ℂ_[p]), mulBy l ex (-1) (Xv ())] i) = 0 := by
      intro i; fin_cases i
      · simpa using ccU
      · simpa using cM hex hlex (-1) _ ccU
    have is : ∀ i, IntegralMv (![(Xv () : MvPowerSeries Unit ℂ_[p]), mulBy l ex (-1) (Xv ())] i) := by
      intro i; fin_cases i
      · simpa using (intX () : IntegralMv (Xv () : MvPowerSeries Unit ℂ_[p]))
      · simpa using iNeg hex hlex hZI hZC hp2 hgrp
    have H := power_series_diagonal_linear p (Fin 2) Unit _ _ _ hs is hB
    obtain ⟨hsX, hsC, -, hr⟩ := OpsW.substOps_holds p l ex ph hex (hl0 hex hlex) (Fin 2) Unit _ hs
    have z : MvPowerSeries.subst ![(Xv () : MvPowerSeries Unit ℂ_[p]), mulBy l ex (-1) (Xv ())]
        (0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by
      have := hsC 0 (Xv 0)
      simpa using this
    rw [(hr _ _ c0 c1).2.2.2.2, z] at H
    simp only [hsX, Matrix.cons_val_zero, Matrix.cons_val_one] at H
    exact H
  have P0 : Simeq (be l ex ph 0 0 : MvPowerSeries Unit ℂ_[p]) 0 := by
    have hs : ∀ i : Fin 2, MvPowerSeries.constantCoeff ((fun _ => (0 : MvPowerSeries Unit ℂ_[p])) i) = 0 :=
      fun _ => map_zero _
    have is : ∀ i : Fin 2, IntegralMv ((fun _ => (0 : MvPowerSeries Unit ℂ_[p])) i) := fun _ => int0
    have H := power_series_diagonal_linear p (Fin 2) Unit _ _ _ hs is hB
    obtain ⟨hsX, hsC, -, hr⟩ := OpsW.substOps_holds p l ex ph hex (hl0 hex hlex) (Fin 2) Unit _ hs
    have z : MvPowerSeries.subst (fun _ : Fin 2 => (0 : MvPowerSeries Unit ℂ_[p]))
        (0 : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by
      have := hsC 0 (Xv 0)
      simpa using this
    rw [(hr _ _ c0 c1).2.2.2.2, z, hsX, hsX] at H
    exact H
  have e0 : add l ex (Xv ()) (mulBy l ex (-1) (Xv ())) = (0 : MvPowerSeries Unit ℂ_[p]) := by
    have := addM hex hlex _ ccU 1 (-1)
    rw [mul1 hex hlex _ ccU, add_neg_cancel, mul0 hex hlex _ ccU] at this
    exact this
  have e00 : add l ex (0 : MvPowerSeries Unit ℂ_[p]) 0 = 0 := addZ hex hlex (0 : MvPowerSeries Unit ℂ_[p]) (map_zero _)
  have Q : Simeq (MvPowerSeries.C (zc 2) * phAt ph (Xv ()) : MvPowerSeries Unit ℂ_[p]) 0 := by
    have H := simeq_add (simeq_add P1 P0) hphi
    refine simeq_congr ?_ (simeq_symm H)
    simp only [be, e0, e00, zTwo, map_ofNat]
    ring
  exact Scale hZS zMul zOne _ 2 uTwo Q
end PI.SZGW
