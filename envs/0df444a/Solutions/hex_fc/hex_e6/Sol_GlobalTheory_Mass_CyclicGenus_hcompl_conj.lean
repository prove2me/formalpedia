-- Prove2me | solution 1 for GlobalTheory.Mass.CyclicGenus.hcompl_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:22:02.802881+00:00
-- url     : https://prove2.me/submissions/7a679591-c91d-4ab2-a20b-861057952eae

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Theorems.hex_c5.hex_59.Thm_GlobalTheory_Mass_CyclicGenus_cj_cj
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mass_CyclicGenus_mem_conj
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_52.hex_e6.Thm_GlobalTheory_Mass_Hyperplane_cj_cj
import Theorems.hex_4e.hex_56.Thm_GlobalTheory_Mass_SplitOver_cj_cj
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_Mass_SplitOver_mem_conj
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.CyclicGenus
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mass.CyclicGenus
theorem _root_.solution (P : Ideal (𝓞 K)) :
    hcompl (K := K) (conjIdeal (K := K) P) = hcompl (K := K) P := by
  have key : ∀ (Q : Ideal (𝓞 K)) (s : 𝓞 K),
      (∀ t : 𝓞 K, algebraMap (𝓞 K) K t = star (algebraMap (𝓞 K) K s) → t ∉ Q) ↔ cj s ∉ Q := by
    intro Q s
    constructor
    · intro H; exact H _ (locBasic_sigma_spec _ _ s)
    · intro H t e
      have : t = cj s := genusCovol_hinj (by rw [locBasic_sigma_spec, e])
      rwa [this]
  unfold hcompl
  congr 1
  ext s
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, key, key, mem_conj, mem_conj, cj_cj]
  exact and_comm
end GlobalTheory.Mass.CyclicGenus
