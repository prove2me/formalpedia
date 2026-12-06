-- Prove2me | solution 1 for GlobalTheory.LocalUnit.maximalIdeal_le_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:40.03361+00:00
-- url     : https://prove2.me/submissions/a82a5f41-9010-4d5b-bcb1-10bed5eadd30

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]
namespace GlobalTheory.LocalUnit
theorem _root_.solution [IsLocalRing O] [IsLocalRing B] [Module.Finite O B] (I : Ideal O)
    (hI : IsLocalRing.maximalIdeal O ≤ I.radical) :
    IsLocalRing.maximalIdeal B ≤ (I.map (algebraMap O B)).radical := by
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro Q ⟨hQ, hQp⟩
  have h1 : IsLocalRing.maximalIdeal O ≤ Q.comap (algebraMap O B) :=
    hI.trans ((Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.1 hQ))
  have h2 : (Q.comap (algebraMap O B)).IsMaximal := by
    rw [← (IsLocalRing.maximalIdeal.isMaximal O).eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1]
    infer_instance
  exact (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q h2)).ge
end GlobalTheory.LocalUnit
