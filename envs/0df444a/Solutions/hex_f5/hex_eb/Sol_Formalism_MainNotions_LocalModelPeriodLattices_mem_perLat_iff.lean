-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.mem_perLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:14:27.725513+00:00
-- url     : https://prove2.me/submissions/2f0130d2-5c1b-44ae-b757-28a42c98b79b

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_ee.hex_72.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gdd_eq_idl
import Theorems.hex_51.hex_71.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conjF_eq_complexConj
import Theorems.hex_03.hex_92.Thm_Formalism_FourierDecayAlt_P_S6x1_mem_twLat
import Theorems.hex_b5.hex_d5.Thm_Formalism_FourierDecayAlt_P_S6x2_mem_twLat
import Theorems.hex_71.hex_fa.Thm_Formalism_FourierDecayAlt_P_S6x3_mem_twLat
import Theorems.hex_ed.hex_52.Thm_Formalism_FourierDecayAlt_P_S6x4_mem_twLat
import Theorems.hex_1e.hex_52.Thm_Formalism_FourierDecayAlt_P_S6x5_mem_twLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (ν s : ℕ) (h1 : LaIsPeriod δ M ν s)
    (t : D.host.E) :
    letI := cmE D; t ∈ Formalism.FourierDecayAlt.S6.perLat D.host.E (Lat.gS D) ν s ↔ t ∈ La M δ ν s := by
  have := cmE D
  rw [h1 t, Formalism.FourierDecayAlt.S6.perLat, Formalism.FourierDecayAlt.P.S6x1.mem_twLat, gdd_eq_idl, gdd_eq_idl,
    conjF_eq_complexConj]
end Formalism.MainNotions.LocalModelPeriodLattices
