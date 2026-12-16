-- Prove2me | solution 1 for GlobalTheory.RealMult.LevFlat.combQ_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:36:37.748018+00:00
-- url     : https://prove2.me/submissions/d2992b4c-1812-4a69-940e-2b34f139e636

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFlatUniversalTorsionTuple
import Definitions.hex_87.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsIdempotentElemRangeSpMapSubset
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Theorems.hex_db.hex_92.Thm_GlobalTheory_RealMult_LevFlat_comb_rep
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.LevFlat
variable {M O : Type} [CommGroup M] [CommRing O] (ρ : O → M →* M)
variable {ρ}
namespace GlobalTheory.RealMult.LevFlat
theorem _root_.solution (h : IsAct ρ) {N : ℕ} {u : Fin 2 → M} (hu : ∀ i, u i ^ N = 1)
    (hsurj : ∀ y, y ^ N = 1 → ∃ a b, y = comb ρ u a b) : Function.Surjective (combQ h hu) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, b, rfl⟩ := hsurj y hy
  exact ⟨(Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b), Subtype.ext (comb_rep h hu a b)⟩
end GlobalTheory.RealMult.LevFlat
