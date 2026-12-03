-- Prove2me | solution 2 for Formalism.BasicNotions.D7.periodIdentity_iff_period_kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:06:07.262132+00:00
-- url     : https://prove2.me/submissions/f61c76b8-a96e-4291-ac62-618178963ac8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Theorems.hex_c6.hex_c4.Thm_Formalism_BasicNotions_Rows_Data_sec_iota
import Theorems.hex_cf.hex_0c.Thm_Formalism_BasicNotions_D7_perCol_add
import Theorems.hex_19.hex_bc.Thm_Formalism_BasicNotions_D7_perCol_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace D7
theorem _root_.solution (D : D7) (h : Rows.BuDefQ D.what₂) : Rows.PeriodIdentityOnDegreeZero D.what₂ ↔ Rows.PerKillsU D.what₂ := by
  constructor
  · intro hV u φ F hF
    have h0 : D.what₂.iota D.what₂.mu0 F = 0 := hF.2
    rw [hV u φ F hF.1, h0, h u φ 0, map_zero, D.perCol_zero]
  · intro hK u φ F hF
    set n : D.what₂.Amb D.what₂.mu0 := (D.what₂.Usp D.what₂.mu0).starProjection F with hn
    have hnU : n ∈ D.what₂.Usp D.what₂.mu0 := Submodule.starProjection_apply_mem _ _
    have hq : F - n ∈ D.what₂.Qsp D.what₂.mu0 :=
      ⟨Submodule.sub_mem _ hF hnU.1, Submodule.sub_starProjection_mem_orthogonal F⟩
    have hι : D.what₂.iota D.what₂.mu0 F = D.what₂.iota D.what₂.mu0 (F - n) := by
      have : D.what₂.iota D.what₂.mu0 n = 0 := hnU.2
      rw [map_sub, this, sub_zero]
    have hF' : F = (F - n) + n := by abel
    rw [h u φ, hι, D.what₂.sec_iota _ _ hq]
    conv_lhs => rw [hF']
    rw [D.perCol_add, hK u φ n hnU, add_zero]
end D7
end Formalism.BasicNotions
