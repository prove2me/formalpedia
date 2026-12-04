-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.card_autLz_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:47.374725+00:00
-- url     : https://prove2.me/submissions/9f51d256-1d9c-47d7-a6a5-e54ac74c9c55

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Theorems.hex_14.hex_b6.Thm_Formalism_L2_SG_Pf_Act_gamL_levi_bij
import Theorems.hex_a2.hex_26.Thm_Formalism_L2_SG_Pf_Act_gamL_autLz_bij
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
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
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.NormCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict Formalism.L2.SG.Pf.LatDictK
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
variable {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (TR : TypedRed X) (hK : X.LevelSubgroupCharacter) (hN : Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u hK)
    (q : {Λ // Λ ∈ what₂}) : Nat.card (autLz D (X.Fu u) q.1) = Nat.card (Aset TR cs q) := (Nat.card_congr (Equiv.ofBijective _ (gamL_autLz_bij cs hK hN q))).symm.trans
    (Nat.card_congr (Equiv.ofBijective _ (gamL_levi_bij cs TR hK hN q)))
end Formalism.L2.SG.Pf.Act
