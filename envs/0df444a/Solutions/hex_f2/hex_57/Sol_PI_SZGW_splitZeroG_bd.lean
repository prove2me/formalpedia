-- Prove2me | solution 1 for PI.SZGW.splitZeroG_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:33:42.502134+00:00
-- url     : https://prove2.me/submissions/3474ec31-7cf3-4e96-b6a2-fb9710d59935

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Theorems.hex_cb.hex_5c.Thm_PI_SZGW_hPh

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
namespace PI.SZGW
theorem _root_.solution (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) {p : ℕ} [Fact p.Prime]
    {l ex ph : PowerSeries ℂ_[p]} (hex : PowerSeries.constantCoeff ex = 0)
    (hlex : PowerSeries.subst ex l = PowerSeries.X) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2)))
    (hphi : Simeq (phAt ph (mulBy l ex (-1) (Xv ())) : MvPowerSeries Unit ℂ_[p]) (phAt ph (Xv ())))
    (a b : ℤ_[p]) (hu : IsUnit (a - b))
    (hc : Simeq (be l ex ph (mulBy l ex (zc a) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (be l ex ph (Xv 0) (mulBy l ex (zc b) (Xv 1)))) :
    Simeq (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0 ∧
      Simeq (phAt ph (Xv ()) : MvPowerSeries Unit ℂ_[p]) 0 := by
  have hB' := hB (ph := ph) hex hlex hZS hZC hp2 hgrp hbi a b hu hc
  exact ⟨hB', hPh (ph := ph) hex hlex hZS hZI hZC hp2 hgrp hB' hphi⟩
end PI.SZGW
