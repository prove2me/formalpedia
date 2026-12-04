-- Prove2me | solution 1 for Formalism.L2.SG.SettingExistsAdapted.transport_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:25:11.065871+00:00
-- url     : https://prove2.me/submissions/63f72bd2-82ac-42e1-99ab-f4a8c67ca155

import Mathlib
import Definitions.hex_f2.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SettingExistsMeasured
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_a7.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SettingExistsAdapted
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SettingExistsAdapted
open Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.ColDict Matrix
open scoped InnerProductSpace
variable {D : D7}
variable (D)
namespace Formalism.L2.SG.SettingExistsAdapted
theorem _root_.solution (F : ∀ u, Formalism.L2.Forms.Forms0 D u) (h1 : WittExists D) (h2 : AdeleIsoExists D)
    (h0g : GenusMatch D F) (h3 : LevelConj D F) (h4 : HcExists D F) (h5 : JExists D F) (X : HidaSetting D)
    (u : D.what₂.Word) :
    ∃ Tr : Transport X u (F u), LevelMatch X Tr (Formalism.L2.SG.Closed.level_subgroup_is_group X) := by
  obtain ⟨wt, hw⟩ := h1 X u
  obtain ⟨ιA, hι⟩ := h2 X
  obtain ⟨g0, hg0⟩ := h0g X u wt ιA hw hι
  obtain ⟨h0, hL, hK⟩ := h3 X u wt ιA g0 hw hι hg0
  choose hcf hcr using h4 X u wt ιA h0 hw hι
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := h5 X u wt hw
  exact ⟨⟨wt, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ιA, hι.1, hι.2, h0, hcf, hcr, J, hJ1, hJ2, hJ3⟩, hL, hK⟩
end Formalism.L2.SG.SettingExistsAdapted
