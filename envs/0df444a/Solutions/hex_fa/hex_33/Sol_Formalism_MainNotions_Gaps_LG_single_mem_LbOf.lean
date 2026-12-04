-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.single_mem_LbOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:02:10.007596+00:00
-- url     : https://prove2.me/submissions/f2deb508-c12a-45fb-bf40-d1c6f1ff1d00

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (k : ℕ) (pz c : 𝓞 E) (t : 𝓞 E) (ht : c * pz = t) (j : Fin k) :
    (Pi.single j (t : E) : Fin k → E) ∈ LbOf k pz := by
  by_cases hj : j.1 = 0
  · have h : (Pi.single j (t : E) : Fin k → E) = c • lbVec k pz j := by
      unfold lbVec
      rw [if_pos hj, ← Pi.single_smul, Algebra.smul_def, ← ht]
      rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h : (Pi.single j (t : E) : Fin k → E) = t • lbVec k pz j := by
      unfold lbVec
      rw [if_neg hj, ← Pi.single_smul, Algebra.smul_def, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end Formalism.MainNotions.Gaps.LG
