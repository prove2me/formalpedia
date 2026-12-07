-- Prove2me | Theorems.hex_02.hex_22.Thm_P2M_RH_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im_138b6556eae2c57e
-- name    : P2M_RH_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im_138b6556eae2c57e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:55:32.544827+00:00
-- url     : https://prove2.me/theorems/0222e826-d1ca-52e2-8d99-15f19d940887
-- title:
--   P2 M RH Positivity Theory Rg Bc B F F0 cas inf Of im 138b6556eae2c57e: P2 M RH Positivity Theory Rg Bc B F F0 cas inf Of im 138b6556eae2c57e
-- statement:
--   The P2 M RH Positivity Theory Rg Bc B F F0 cas inf Of im 138b6556eae2c57e construction uses the P2 M RH Positivity Theory Rg Bc B F F0 cas inf Of im 138b6556eae2c57e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CasimirInfinity/CasInfOfIm.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CasimirInfinity/CasInfOfIm.lean#L30-L41

import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ec.hex_b6.Def_Development_DiscreteGroups_PiInvariants_CasimirInfinity_CasInfOfIm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0

theorem P2M_RH_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im_138b6556eae2c57e {n : ℕ} (lam : Fin n → ℤ) : (cas (infOf lam)).im = 0 := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«F0».«cas_infOf_im» := P2M_RH_PositivityTheory_Rg_BcB_F_F0_cas_infOf_im_138b6556eae2c57e
