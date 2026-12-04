-- Prove2me | Theorems.hex_32.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_LatDict__O_symm_coe_701bca553980
-- name    : P2M_Formalism_L2_SG_Pf_LatDict__O_symm_coe_701bca553980
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:46:01.707129+00:00
-- url     : https://prove2.me/theorems/32d1824e-d17d-59ca-82ac-ce03e9ccf600
-- title:
--   P2 M Formalism L2 SG Pf Lat Dict  O symm coe 701bca553980: P2 M Formalism L2 SG Pf Lat Dict  O symm coe 701bca553980
-- statement:
--   The P2 M Formalism L2 SG Pf Lat Dict  O symm coe 701bca553980 construction uses the P2 M Formalism L2 SG Pf Lat Dict  O symm coe 701bca553980 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L754-L756
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean#L754-L756

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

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
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_LatDict__O_symm_coe_701bca553980 (a : 𝓞 D.host.E) : (((ιO X).symm a : 𝓞 X.B.I.E) : X.B.I.E) = X.ιE.symm (a : D.host.E) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LatDict».«ιO_symm_coe» := P2M_Formalism_L2_SG_Pf_LatDict__O_symm_coe_701bca553980
