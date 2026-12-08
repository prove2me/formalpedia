-- Prove2me | Theorems.hex_0d.hex_f9.Thm_Formalism_MainNotions_TestSideCounting_VS_eq
-- name    : Formalism.MainNotions.TestSideCounting.VS_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T22:18:16.504281+00:00
-- url     : https://prove2.me/theorems/0df97979-c3b6-57f4-adda-506d39bc68a4
-- title:
--   Test Side Counting: VS eq
-- statement:
--   The Test Side Counting construction uses the VS eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockRAddRight.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockRAddRight.lean#L32-L37

import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_4e.hex_66.Thm_Formalism_L2_G_Model_flat_lam
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS
  letterWt_anti flat_lam)
open Formalism.L2.G.Model.TS
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] {n' m : ℕ}

theorem Formalism.MainNotions.TestSideCounting.VS_eq (Kf : Type) [Field Kf] {n' m : ℕ} (d : Fin n' → ℕ) :
    VS Kf m (vecE n') d = Vsp Kf (flW (m := m) d) := by sorry
