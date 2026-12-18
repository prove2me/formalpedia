-- Prove2me | solution 1 for GlobalTheory.Port.natVal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:33.529084+00:00
-- url     : https://prove2.me/submissions/802b3ed2-84ac-4033-99e9-6ec19f47c92c

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_7f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BaseLatticeSelfDualOfLocalEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Port
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (T : ℕ) (hT : (T : 𝓞 F) ∉ v.asIdeal) :
    Valued.v ((T : ℕ) : v.adicCompletion F) = 1 := by
  have h : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (T : 𝓞 F))) =
      v.valuation F (algebraMap (𝓞 F) F (T : 𝓞 F)) := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  rw [HeightOneSpectrum.valuation_of_algebraMap, (v.intValuation_eq_one_iff_mem_primeCompl _).2 hT] at h
  have e : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (T : 𝓞 F)) = ((T : ℕ) : v.adicCompletion F) := by
    rw [map_natCast, map_natCast]
  rwa [e] at h
end GlobalTheory.Port
