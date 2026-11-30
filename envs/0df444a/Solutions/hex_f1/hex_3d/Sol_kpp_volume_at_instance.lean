-- Prove2me | solution 1 for kpp_volume_at_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:09:45.151542+00:00
-- url     : https://prove2.me/submissions/cc26e4b5-2c8d-4384-b7ae-06c8acaa2da4

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
import Definitions.hex_5e.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataKppVol
import Theorems.hex_68.hex_ff.Thm_PI_MassDataKppVolLemmas_global_index_every_setting
import Theorems.hex_68.hex_6f.Thm_PI_MassDataKppVolLemmas_idxProdAll_of
import Theorems.hex_9e.hex_5f.Thm_PI_MassDataKppVolLemmas_locIdxAll
import Theorems.hex_87.hex_33.Thm_PI_MassDataKppVolLemmas_locPosAll
import Theorems.hex_3f.hex_7a.Thm_PI_MassDataKppVolLemmas_massDataKppVol_of
import Theorems.hex_ce.hex_76.Thm_PI_MassDataKppVolLemmas_single_component_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
    (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
    (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
    (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X)) (A : Formalism.L2.SG.TypedSets.AnIn),
    Formalism.L2.SG.TypedSets.KppVolAt X hb hK FdN FdN' u u' X0 L A :=
  PI.MassDataKppVolLemmas.massDataKppVol_of PI.MassDataKppVolLemmas.global_index_every_setting PI.MassDataKppVolLemmas.locIdxAll
    PI.MassDataKppVolLemmas.locPosAll (PI.MassDataKppVolLemmas.idxProdAll_of PI.MassDataKppVolLemmas.single_component_surjective)
