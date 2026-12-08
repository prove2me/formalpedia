-- Prove2me | solution 1 for GlobalTheory.EisMaxCompare.tens_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:34.050551+00:00
-- url     : https://prove2.me/submissions/973b68bf-cfd3-482d-9ea7-e24658f9c320

import Mathlib
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedean
import Definitions.hex_2d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelic
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlace
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Theorems.hex_8f.hex_be.Thm_GlobalTheory_EisMaxCompare_coord_map
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Doubling Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField GlobalTheory.EisLine GlobalTheory.Eis
  IsDedekindDomain TensorProduct
open Formalism.UG (cT UJ bc IsInertAt)
open GlobalTheory GlobalTheory.EisMaxCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.EisMaxCompare
theorem _root_.solution {x y : AF F ⊗[F] E} (hw : ∀ w, compInf F E w x = compInf F E w y)
    (hv : ∀ v, compFin F E v x = compFin F E v y) : x = y := by
  classical
  let b := Module.Basis.ofVectorSpace F E
  apply (equivFinsuppOfBasisRight (M := AF F) b).injective
  ext i
  refine Prod.ext (funext fun w => ?_) (RestrictedProduct.ext _ _ fun v => ?_)
  · have h1 := coord_map b (evInf F w) x i
    have h2 := coord_map b (evInf F w) y i
    have h3 : Algebra.TensorProduct.map (evInf F w) (AlgHom.id F E) x =
      Algebra.TensorProduct.map (evInf F w) (AlgHom.id F E) y := hw w
    rw [h3, h2] at h1
    exact h1.symm
  · have h1 := coord_map b (evFin F v) x i
    have h2 := coord_map b (evFin F v) y i
    have h3 : Algebra.TensorProduct.map (evFin F v) (AlgHom.id F E) x =
      Algebra.TensorProduct.map (evFin F v) (AlgHom.id F E) y := hv v
    rw [h3, h2] at h1
    exact h1.symm
end GlobalTheory.EisMaxCompare
