-- Prove2me | solution 1 for PositivityTheory.jumpWindows.GoodInverseDenseRange.continuous_fS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:38.260718+00:00
-- url     : https://prove2.me/submissions/3e10455a-e76f-470f-a292-0ffb9124359c

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_f6.hex_14.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous_fSr
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution (S : Finset (Pl E)) : Continuous (fS S) := by
  let g : ((v : S) → v.1.adicCompletion E) →
      RestrictedProduct (fun v : Pl E => v.adicCompletion E) (fun v => (v.adicCompletionIntegers E : Set (v.adicCompletion E)))
        (𝓟 (↑S : Set (Pl E))ᶜ) :=
    fun p => ⟨fSr S p, Filter.eventually_principal.2 (fSr_int S p)⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.2 (continuous_fSr S)
  have hle : (cofinite : Filter (Pl E)) ≤ 𝓟 (↑S : Set (Pl E))ᶜ :=
    Filter.le_principal_iff.2 S.finite_toSet.compl_mem_cofinite
  exact (RestrictedProduct.continuous_inclusion hle).comp hg
end PositivityTheory.jumpWindows.GoodInverseDenseRange
