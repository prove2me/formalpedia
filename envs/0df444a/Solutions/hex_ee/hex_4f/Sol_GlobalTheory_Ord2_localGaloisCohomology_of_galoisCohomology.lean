-- Prove2me | solution 1 for GlobalTheory.Ord2.localGaloisCohomology_of_galoisCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:51:29.435889+00:00
-- url     : https://prove2.me/submissions/ea28b628-941a-4a91-b1af-52847e3616e8

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlochKatoCocycleUnramifiedAndGreenbergOrdinaryStatement
import Definitions.hex_c8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishesStatement
import Definitions.hex_59.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StrictVanishingDualOfLiteratureStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
import Definitions.hex_c3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocPublishedOfLitCoh
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
namespace GlobalTheory.Ord2
theorem _root_.solution (h : GlobalTheory.Mem.LiteralAutomorphy.LitCoh) : Loc.LocalPublishedTheorems :=
  ⟨h.lfK, h.ltK, h.leK, h.lf, h.lt, h.le, h.bk⟩
end GlobalTheory.Ord2
