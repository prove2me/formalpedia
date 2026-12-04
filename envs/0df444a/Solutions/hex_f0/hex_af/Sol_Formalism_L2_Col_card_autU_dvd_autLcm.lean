-- Prove2me | solution 1 for Formalism.L2.Col.card_autU_dvd_autLcm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:39:40.868001+00:00
-- url     : https://prove2.me/submissions/a2f82bb8-af92-4222-a3f9-e1ae54c313c4

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_bd.hex_65.Thm_Formalism_L2_Col_autLcm_mem
import Theorems.hex_72.hex_e1.Thm_Formalism_L2_Col_card_autU_dvd_minkM
import Theorems.hex_f4.hex_cb.Thm_Formalism_BasicNotions_minkM_pos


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
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
variable {E n}
namespace Formalism.L2.Col
theorem _root_.solution (hE : PosStar E) (N : UniLat E n) : Nat.card (autU E n N) ∣ autLcm E n := (autLcm_mem (minkM_pos _) (card_autU_dvd_minkM hE)).2 N
end Formalism.L2.Col
