-- Prove2me | solution 1 for Formalism.L2.Col.formGSD_stab_dvd_dGamAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:54:00.694842+00:00
-- url     : https://prove2.me/submissions/db698165-02ef-40e8-8273-8afe9bbb3623

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_a0.hex_d0.Thm_Formalism_L2_Col_card_autU_dvd_dGamAut
import Theorems.hex_10.hex_4c.Thm_Formalism_L2_Col_formGSD_stab_dvd_autU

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
variable {X : Fields} {R : Ranks} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hn : n ≤ R.N R.m) (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
    (d : DecoSet X.E n ST SG) : Nat.card (MulAction.stabilizer (formGSD C Λ).G d) ∣ dGamAut X R := (formGSD_stab_dvd_autU C Λ d).trans (card_autU_dvd_dGamAut hX hn _)
end Formalism.L2.Col
