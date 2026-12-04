-- Prove2me | Theorems.hex_39.hex_44.Thm_P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locCTied_of__1ef10feb32fb
-- name    : P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locCTied_of__1ef10feb32fb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:48.437291+00:00
-- url     : https://prove2.me/theorems/3944d3e2-6f76-5660-966f-6db7dec2837a
-- title:
--   P2 M Formalism L2 SG Pf Full Local Dual Agreement loc CTied of  1ef10feb32fb: P2 M Formalism L2 SG Pf Full Local Dual Agreement loc CTied of  1ef10feb32fb
-- statement:
--   The P2 M Formalism L2 SG Pf Full Local Dual Agreement loc CTied of  1ef10feb32fb construction uses the P2 M Formalism L2 SG Pf Full Local Dual Agreement loc CTied of  1ef10feb32fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullTied.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/FullTied.lean#L30-L31

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_a6.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullTied
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FullLocalDualAgreement
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locCTied_of__1ef10feb32fb (h1 : Formalism.L2.SG.Pf.LocCP.LocDualC) (h4 : Formalism.L2.SG.Pf.LocCP.LocHaarC) : LocalDualAgreement := by sorry

alias «Formalism».«L2».«SG».«Pf».«FullLocalDualAgreement».«locCTied_of'» := P2M_Formalism_L2_SG_Pf_FullLocalDualAgreement_locCTied_of__1ef10feb32fb
