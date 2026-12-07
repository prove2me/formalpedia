-- Prove2me | solution 1 for GlobalTheory.TheRecTransport.exists_of_repRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:45.158971+00:00
-- url     : https://prove2.me/submissions/0c17fc37-d32d-440b-95c6-dd3bcc8f6af5

import Mathlib
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityUniqueOf
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharacters
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymm
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTheRecOfIsRecLit
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_88.hex_03.Thm_GlobalTheory_LocGL_IrrGL_of_eq_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LocLanglands.FieldCompat GlobalTheory.LocLanglands.TransportGL
open GlobalTheory GlobalTheory.TheRecTransport
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']
namespace GlobalTheory.TheRecTransport
theorem _root_.solution {i : k ≃+* k'} {n : ℕ} (π : IrrRep (GL (Fin n) k)) {x' : IrrGL k'} (H : RepRel i (cls π) x') :
    ∃ (π' : IrrRep (GL (Fin n) k')) (e : π.V ≃ₗ[ℂ] π'.V), x' = cls π' ∧
      ∀ g v, e (π.ρ g v) = π'.ρ (GeneralLinearGroup.map i.toRingHom g) (e v) := by
  obtain ⟨m, π₀, π', e, h1, rfl, he⟩ := H
  obtain rfl : n = m := congrArg Sigma.fst h1
  obtain ⟨φ⟩ := (IrrGL.of_eq_of (π := π.ρ) (σ := π₀.ρ) (hs := π.smooth) (hi := π.irr) (hs' := π₀.smooth)
    (hi' := π₀.irr)).1 h1
  refine ⟨π', φ.toLinearEquiv.trans e, rfl, fun g v => ?_⟩
  have h2 : φ.toLinearEquiv (π.ρ g v) = π₀.ρ g (φ.toLinearEquiv v) := φ.toIntertwiningMap.isIntertwining _ _ g v
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, he]
end GlobalTheory.TheRecTransport
