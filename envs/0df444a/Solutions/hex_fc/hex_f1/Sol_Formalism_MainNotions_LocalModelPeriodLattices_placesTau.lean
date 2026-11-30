-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.placesTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:46:26.70987+00:00
-- url     : https://prove2.me/submissions/9f4df184-6934-42c6-abce-19a71e7934d6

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
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_9c.hex_54.Thm_Formalism_MainNotions_LocalModelPeriodLattices_emb_injective
import Theorems.hex_4a.hex_a5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conj_emb
import Theorems.hex_12.hex_94.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cc_notMem
import Theorems.hex_38.hex_9f.Thm_Formalism_FourierDecayAlt_P_degreeFacts_statement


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : PlacesTau D := by
  have := cmE D
  intro l
  have hinj : Function.Injective
      (fun τ : D.what₂.Tau => InfinitePlace.mk (D.host.emb (D.eTau τ))) := by
    intro τ τ' h
    rcases InfinitePlace.mk_eq_iff.1 h with h | h
    · exact D.eTau.injective (Subtype.ext (emb_injective D h))
    · exfalso
      rw [conj_emb] at h
      have h1 := emb_injective D h
      apply cc_notMem D.R.toFrame
      have h2 : D.R.cc =
          ((D.eTau τ' : D.R.Psi) : D.R.GG) *
            ((D.eTau τ : D.R.Psi) : D.R.GG)⁻¹ := by
        rw [← h1]; group
      rw [h2]
      exact (D.R.Psi).mul_mem (D.eTau τ').2 ((D.R.Psi).inv_mem (D.eTau τ).2)
  have hcard : Fintype.card D.what₂.Tau = Fintype.card (InfinitePlace D.host.E) := by
    rw [D.what₂.card_Tau, (Formalism.FourierDecayAlt.P.degreeFacts_statement D.host.E).2.1, deg_eq]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  exact Fintype.prod_bijective _ hbij _ _ (fun τ => (InfinitePlace.apply _ _).symm)
end Formalism.MainNotions.LocalModelPeriodLattices
