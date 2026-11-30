-- Prove2me | solution 1 for GeneralPieces.GenF.braW_C_JpV_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:53:06.536757+00:00
-- url     : https://prove2.me/submissions/13f5186c-67be-4f62-9aba-09df3b03ad8b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
import Theorems.hex_d7.hex_ed.Thm_GeneralPieces_GenF_lin1_JpV
import Theorems.hex_8e.hex_2c.Thm_GeneralPieces_GenF_bra_single_JpV
import Theorems.hex_ac.hex_12.Thm_GeneralPieces_GenF_braW_C_lin_mul
import Theorems.hex_f0.hex_a1.Thm_GeneralPieces_Series_cf_add
import Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
import Theorems.hex_c1.hex_de.Thm_GeneralPieces_Series_cf_smul
import Theorems.hex_3f.hex_52.Thm_GeneralPieces_Series_cf_sub
import Theorems.hex_50.hex_0d.Thm_GeneralPieces_Series_cf_zero
attribute [local simp] GeneralPieces.Series.cf_add
attribute [local simp] GeneralPieces.Series.cf_neg
attribute [local simp] GeneralPieces.Series.cf_smul
attribute [local simp] GeneralPieces.Series.cf_sub
attribute [local simp] GeneralPieces.Series.cf_zero



set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
namespace GeneralPieces.GenF
theorem _root_.solution (σ : Multiset ℕ) (n : ℕ) (w : W) :
    braW σ (MvPowerSeries.C (JpV n) * w) = ∑ l ∈ σ.toFinset, MvPowerSeries.C ((bet n l : ℚ) • mo 0 ((l : ℤ) - n)) * braW (σ.erase l) w := by
  rw [braW_C_lin_mul (lin1_JpV n)]
  simp only [bra_single_JpV]
end GeneralPieces.GenF
