-- Prove2me | solution 1 for subgroup_hypothesis_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:07.160641+00:00
-- url     : https://prove2.me/submissions/a1510b0d-ba69-47ae-957d-14376480677c

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
import Definitions.hex_76.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SubgroupHypothesisHolds
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_a9.hex_31.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_mul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_37.hex_df.Thm_WlocSk_UnitaryGroupBasics_mem_n_inv
import Theorems.hex_44.hex_85.Thm_WlocSk_UnitaryGroupBasics_mem_n_mul
import Theorems.hex_c9.hex_7a.Thm_WlocSk_UnitaryGroupBasics_psiGen_conj
import Theorems.hex_73.hex_87.Thm_WlocSk_UnitaryGroupBasics_psiGen_mul
import Theorems.hex_4a.hex_4a.Thm_WlocSk_UnitaryGroupBasics_psiGen_norm
import Theorems.hex_b3.hex_02.Thm_WlocSk_UnitaryGroupBasics_uw_conj_mem
import Theorems.hex_25.hex_90.Thm_WlocSk_UnitaryGroupBasics_uw_inv
import Theorems.hex_5f.hex_c5.Thm_WlocSk_UnitaryGroupBasics_uw_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S WlocSk.UnitaryGroupBasics
noncomputable section
theorem _root_.solution : WlocSk.SGrp := by
  intro k r z c hz _
  refine ⟨fun h hh => hh.1, fun m hm => hm.1, ?_, ?_, ?_⟩
  · intro h hh h' hh'
    exact ⟨uw_mul hh hh', uw_inv hh, Matrix.mul_nonsing_inv _ (isUnit_of_uh hh.1)⟩
  · intro m hm m' hm'
    exact ⟨mem_n_mul hm hm', mem_n_inv hm, Matrix.mul_nonsing_inv _ (isUnit_of_uh hm.1),
      psiGen_mul z c hz hm hm', psiGen_norm z c m⟩
  · intro h hh m hm
    exact ⟨uw_conj_mem hh hm, psiGen_conj z c hh⟩
