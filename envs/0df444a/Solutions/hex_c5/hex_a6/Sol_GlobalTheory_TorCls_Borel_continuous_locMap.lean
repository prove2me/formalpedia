-- Prove2me | solution 1 for GlobalTheory.TorCls.Borel.continuous_locMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:44.445081+00:00
-- url     : https://prove2.me/submissions/d4b2dbe2-97f8-4f1c-9995-94e6a7c03c56

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetAwayP
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedZeroLocusGL
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorus
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open NumberField GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.Borel
variable {N : ℕ} {S : Set (MvPolynomial (Fin N × Fin N) ℚ)} (hS : HeckeCharacterZeroLocus.IsGroupLocus S)
namespace GlobalTheory.TorCls.Borel
theorem _root_.solution {R R' : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [CommRing R']
    [Algebra ℚ R'] [TopologicalSpace R'] (f : R →ₐ[ℚ] R') (hf : Continuous f) :
    Continuous (locMap hS f) := by
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.units_map _ ?_).comp continuous_subtype_val
  exact Continuous.matrix_map continuous_id hf
end GlobalTheory.TorCls.Borel
