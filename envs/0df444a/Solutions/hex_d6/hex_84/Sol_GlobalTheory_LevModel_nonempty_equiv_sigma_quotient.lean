-- Prove2me | solution 1 for GlobalTheory.LevModel.nonempty_equiv_sigma_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:55:56.024714+00:00
-- url     : https://prove2.me/submissions/0dba1ec0-f5fa-4127-9f01-bf1909e379b5

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_d5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComponentOverBaseRationalIsometry
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjIsometryMovesCoverPoint
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_a9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFramedLiftsEquivMovedGroupCosets
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LevModel
namespace GlobalTheory.LevModel
theorem _root_.solution {T K G : Type*} [Group G] (Hs : K → Subgroup G) (P : T → K → G → Prop)
    (ex : ∀ y, ∃ k g, P y k g) (w₁ : ∀ y k k' g g', P y k g → P y k' g' → k = k')
    (w₂ : ∀ y k g g', P y k g → P y k g' → g⁻¹ * g' ∈ Hs k)
    (inj : ∀ y y' k g g', P y k g → P y' k g' → g⁻¹ * g' ∈ Hs k → y = y')
    (surj : ∀ k g, ∃ y, P y k g) : Nonempty (T ≃ Σ k, G ⧸ Hs k) := by
  choose kk gg hP using ex
  have val : ∀ y k g, P y k g → (⟨kk y, (gg y : G ⧸ Hs (kk y))⟩ : Σ k, G ⧸ Hs k) = ⟨k, (g : G ⧸ Hs k)⟩ := by
    intro y k g h
    obtain rfl := w₁ y _ _ _ _ (hP y) h
    exact congrArg _ (QuotientGroup.eq.2 (w₂ y _ _ _ (hP y) h))
  refine ⟨Equiv.ofBijective (fun y => ⟨kk y, (gg y : G ⧸ Hs (kk y))⟩) ⟨fun y y' e => ?_, ?_⟩⟩
  · have key : ∀ k (g : G), P y' k g → (⟨kk y, (gg y : G ⧸ Hs (kk y))⟩ : Σ k, G ⧸ Hs k) = ⟨k, (g : G ⧸ Hs k)⟩ → y = y' := by
      intro k g h e'
      obtain ⟨rfl, e₂⟩ := Sigma.mk.inj_iff.1 e'
      exact inj _ _ _ _ _ (hP y) h (QuotientGroup.eq.1 (eq_of_heq e₂))
    exact key _ _ (hP y') e
  · rintro ⟨k, q⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨y, hy⟩ := surj k g
      exact ⟨y, val y k g hy⟩
end GlobalTheory.LevModel
