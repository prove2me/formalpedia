-- Prove2me | Theorems.hex_2d.hex_00.Thm_PIW_MassDataColumns_card_dc_congr
-- name    : PIW.MassDataColumns.card_dc_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:06:43.613349+00:00
-- url     : https://prove2.me/theorems/2d007516-d291-5c4e-9358-49dfbeacb339
-- title:
--   Mass Data Columns: card dc congr
-- statement:
--   The Mass Data Columns construction uses the card dc congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Transfer.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Transfer.lean#L15-L37

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix

theorem PIW.MassDataColumns.card_dc_congr {G G' : Type} [Group G] [Group G'] (φ : G ≃* G') (Γ K : Subgroup G) (Γ' K' : Subgroup G')
    (hΓ : Γ.map φ.toMonoidHom = Γ') (hK : K.map φ.toMonoidHom = K') :
    Nat.card (DoubleCoset.Quotient (Γ : Set G) (K : Set G)) =
      Nat.card (DoubleCoset.Quotient (Γ' : Set G') (K' : Set G')) := by sorry
