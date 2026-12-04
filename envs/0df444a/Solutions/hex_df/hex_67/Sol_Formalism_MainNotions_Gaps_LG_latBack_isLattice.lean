-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.latBack_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:50:19.795489+00:00
-- url     : https://prove2.me/submissions/fdc60886-c84c-46eb-82bc-f43058092121

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Theorems.hex_65.hex_b9.Thm_Formalism_MainNotions_Gaps_LG_latBack_eq_map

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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (sp : Spaces R F E)
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (M : Submodule (𝓞 E) (Fin R.k → E)) (h : Submodule.IsLattice E M) :
    Submodule.IsLattice E (latBack sp M) where
  fg := by rw [latBack_eq_map]; exact h.fg.map _
  span_eq_top := by
    rw [latBack_eq_map]
    have : ((M.map ((sp.crd0.symm : (Fin R.k → E) →ₗ[E] (sp.X 0).V).restrictScalars (𝓞 E)) :
        Submodule (𝓞 E) (sp.X 0).V) : Set (sp.X 0).V) =
        (sp.crd0.symm : (Fin R.k → E) →ₗ[E] (sp.X 0).V) '' (M : Set (Fin R.k → E)) := rfl
    rw [this, Submodule.span_image, h.span_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact sp.crd0.symm.surjective
end Formalism.MainNotions.Gaps.LG
