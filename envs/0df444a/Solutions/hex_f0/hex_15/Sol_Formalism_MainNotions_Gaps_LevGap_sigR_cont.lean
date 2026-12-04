-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.sigR_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:54:14.832147+00:00
-- url     : https://prove2.me/submissions/76c28c4a-580b-4972-8d6b-07188cfe3938

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_ff.hex_9d.Thm_Formalism_MainNotions_Gaps_LevGap_ringT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.modT
variable [FiniteDimensional F E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (σ : E →ₐ[F] E) : Continuous (sigR σ R) := by
  have := ringT (F := F) (E := E) R
  refine IsModuleTopology.continuous_of_ringHom (R := R) (sigR σ R) ?_
  have h : (sigR σ R).comp (algebraMap R (E ⊗[F] R)) = algebraMap R (E ⊗[F] R) := by
    ext a
    show (Algebra.TensorProduct.map σ (AlgHom.id F R)) ((1 : E) ⊗ₜ[F] a) = (1 : E) ⊗ₜ[F] a
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [h]
  exact continuous_algebraMap R (E ⊗[F] R)
end Formalism.MainNotions.Gaps.LevGap
