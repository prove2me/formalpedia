-- Prove2me | solution 1 for Formalism.L2.Col.dGamAut_dvd_minkM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:48:40.73354+00:00
-- url     : https://prove2.me/submissions/2183b4dd-9ca1-4646-9e60-d18baa34e771

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_77.hex_e7.Thm_Formalism_L2_Col_autLcm_dvd_minkM
import Theorems.hex_be.hex_a7.Thm_Formalism_L2_Col_dGamAut_eq
import Theorems.hex_46.hex_c0.Thm_Formalism_L2_Col_dga_finrank
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) : dGamAut X R ∣ minkM (2 * X.f * R.N R.m) := by
  rw [dGamAut_eq hX]
  have h := autLcm_dvd_minkM (E := X.E) (n := R.N R.m) (posStar_of_ok hX)
  rwa [dga_finrank hX] at h
end Formalism.L2.Col
