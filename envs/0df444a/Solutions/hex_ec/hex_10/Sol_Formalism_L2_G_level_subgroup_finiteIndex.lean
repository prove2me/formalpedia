-- Prove2me | solution 1 for Formalism.L2.G.level_subgroup_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:42.443997+00:00
-- url     : https://prove2.me/submissions/fd0520ed-ad94-4abe-80f1-92f26896f42b

import Definitions.hex_27.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelProdIdx
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_1f.hex_d8.Def_Formalism_PeriodIntegrals_LevelProdIdx
import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
import Theorems.hex_4b.hex_01.Thm_levFinIdx_of_prod
import Theorems.hex_11.hex_72.Thm_level_product_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.G
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (S : Formalism.BasicNotions.HSpace E)
    (Lb : Submodule (𝓞 E) (Fin S.rank → E))
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin S.rank) (E ⊗[F] v.adicCompletion F)))
    (U : Subgroup (GL (Fin S.rank) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (hfin : Module.Finite (𝓞 E) Lb) (hspan : Submodule.span E (Lb : Set (Fin S.rank → E)) = ⊤)
    (hU : ∀ x, x ∈ U ↔ x ∈ UPts hc.sig S.gram (FiniteAdeleRing (𝓞 F) F) ∧ ∀ v, bc (prV (E := E) v) x ∈ Uloc v)
    (hlev : ∀ v, Uloc v ≤ levelVL hc.sig S.gram v Lb)
    (hcof : {v | Uloc v ≠ levelVL hc.sig S.gram v Lb}.Finite)
    (hidx : ∀ v, (Uloc v).relIndex (levelVL hc.sig S.gram v Lb) ≠ 0) :
    Formalism.L2.G.LevFinIdx hc S Lb U :=
  levFinIdx_of_prod level_product_index hc S Lb Uloc U hfin hspan hU hlev hcof hidx
end Formalism.L2.G
