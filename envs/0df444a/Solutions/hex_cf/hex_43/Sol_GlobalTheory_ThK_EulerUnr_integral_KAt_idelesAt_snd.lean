-- Prove2me | solution 1 for GlobalTheory.ThK.EulerUnr.integral_KAt_idelesAt_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:42.720685+00:00
-- url     : https://prove2.me/submissions/c6bf4f6b-830f-485a-bbb6-c6cf831c9a53

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIntegralIdelesFactor
import Theorems.hex_da.hex_a5.Thm_GlobalTheory_ThK_EulerUnr_integral_map_prod_snd_of_prob
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EulerUnr
namespace GlobalTheory.ThK.EulerUnr
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} {X : Spc F E n} (K : Subgroup (UA σ X.J)), IsClosed (K : Set (UA σ X.J)) → ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))), IsNormK K (evFin F v) μK → ∀ (μE : Measure (idelesAt E (evFin F v))), IsNormE E v μE → ∀ (g : UA σ X.J × (AE F E)ˣ → ℝ) (r : idelesAt E (evFin F v) → ℝ), (∀ k ∈ KAt K (evFin F v), ∀ (l : (AE F E)ˣ) (hl : l ∈ idelesAt E (evFin F v)), g (k, l) = r ⟨l, hl⟩) → ∫ q, g q ∂((μK.map Subtype.val).prod (μE.map Subtype.val)) = ∫ l, r l ∂μE := by
  intro F E _ _ _ _ _ σ n X K hKc v μK hμK μE hμE g r hg
  obtain ⟨_, _, _, _, _⟩ := idelesAt_facts E (evFin F v)
  haveI : BorelSpace (UA σ X.J) := ⟨rfl⟩
  haveI : BorelSpace (AE F E)ˣ := ⟨rfl⟩
  haveI : IsProbabilityMeasure μK := ⟨hμK.2⟩
  haveI := hμE.1
  have hK1 : IsClosed (KAt K (evFin F v) : Set (UA σ X.J)) := hKc.inter (isClosed_UAtSub X _)
  exact integral_map_prod_snd_of_prob (MeasurableEmbedding.subtype_coe hK1.measurableSet)
    (MeasurableEmbedding.subtype_coe (isClosed_idelesAt (E := E) (evFin F v)).measurableSet) μK μE g r
    (fun a b => hg _ a.2 _ b.2)
end GlobalTheory.ThK.EulerUnr
