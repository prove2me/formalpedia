-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.lower_set_types_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:53.275153+00:00
-- url     : https://prove2.me/submissions/3ef12969-cace-4564-94dd-d291c9688fbd

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_13.hex_65.Thm_Formalism_MainNotions_G_ColumnFamilies_restTypes
import Theorems.hex_35.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_standardWord_mem_multihomogeneous
import Theorems.hex_cd.hex_8b.Thm_Formalism_MainNotions_G_ColumnFamilies_admissible_word_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : LowerSetTypesSpan := by
  intro F _ _ N n LL B i pi hpi
  ext G
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨hG, hT⟩
    exact (admissible_word_basis D F N n LL B i pi hpi G hG).2 ((restTypes D F N LL n _ pi hpi G).1 hT)
  · intro hG
    have hP : G ∈ Pol F n B := by
      refine (Submodule.span_le.2 ?_) hG
      rintro _ ⟨P, I, hI, -, rfl⟩
      exact standardWord_mem_multihomogeneous F P I hI
    exact ⟨hP, (restTypes D F N LL n _ pi hpi G).2 ((admissible_word_basis D F N n LL B i pi hpi G hP).1 hG)⟩
end Formalism.MainNotions.G.ColumnFamilies
