-- Prove2me | Theorems.hex_08.hex_d4.Thm_PIW_MassDataColumns_mem_conjugate_level_of_local
-- name    : PIW.MassDataColumns.mem_conjugate_level_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:55:27.366162+00:00
-- url     : https://prove2.me/theorems/08d499e2-37fc-5ddf-85c1-31f561923a01
-- title:
--   Mass Data Columns: mem conjugate level of local
-- statement:
--   The Mass Data Columns construction uses the mem conjugate level of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L125-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L125-L156

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}

theorem PIW.MassDataColumns.mem_conjugate_level_of_local (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized)
    (u : D.what₂.Word) (z : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)
    (hz : z ∈ Kf X.B.I.cm.sig X.B.I.J (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
    (hloc : ∀ p : TypX X, ∃ k ∈ X.K2, PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb k) =
      PI.MassDataKppVolLemmas.piV X.B.I p.1 ((finHA X hb (X.xu u))⁻¹ * z * finHA X hb (X.xu u))) :
    z ∈ K2u X hb u := by sorry
