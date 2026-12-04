-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:09:08.92648+00:00
-- url     : https://prove2.me/submissions/5e5d462d-9be3-49a9-9155-ca4b95592947

import Mathlib
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Definitions.hex_e0.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwChar
import Definitions.hex_7e.hex_d1.Def_Development_DiscreteGroups_GlobalIrreducibility_LTw
import Theorems.hex_31.hex_9d.Thm_DiscreteGroups_sglob_DzTw_char_twFD
import Theorems.hex_42.hex_b7.Thm_DiscreteGroups_sglob_DzTw_exists_liftsChar
import Theorems.hex_82.hex_38.Thm_DiscreteGroups_sglob_DzTw_isCusp_twFD
import Theorems.hex_31.hex_76.Thm_DiscreteGroups_sglob_DzTw_isRegularChar_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_LocGL_clTwist_cl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.LocLanglands
  GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LTw := by
  intro E _ _ w g _ i hi n K _ _ hK hn χ₀
  obtain ⟨χ, hχs, hχl⟩ := DzTw.exists_liftsChar i hi χ₀
  have hdet : ∀ k : GL (Fin n) ℤ_[g],
      χ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k))) =
        χ₀ (Matrix.GeneralLinearGroup.det (red g n k)) := by
    intro k
    rw [hχl.1 (Matrix.GeneralLinearGroup.det k) _ ?_]
    · congr 1
      refine Units.ext ?_
      show PadicInt.toZMod ((k : Matrix (Fin n) (Fin n) ℤ_[g]).det) =
        ((red g n k : Matrix (Fin n) (Fin n) (ZMod g))).det
      exact RingHom.map_det _ _
    · show (i.toRingHom.mapMatrix ((algebraMap ℤ_[g] ℚ_[g]).mapMatrix (k : Matrix (Fin n) (Fin n) ℤ_[g]))).det =
        i.toRingHom ((algebraMap ℤ_[g] ℚ_[g]) (k : Matrix (Fin n) (Fin n) ℤ_[g]).det)
      rw [RingHom.map_det, RingHom.map_det]
  refine ⟨χ, hχs, hχl, fun θ hθ τ hτ hθτ σ hσ => ?_⟩
  refine ⟨DzTw.twFD τ χ₀, irrTwist σ (detChar (Fin n) χ) (hχs.detChar (n := Fin n)),
    DzTw.isRegularChar_mul K χ₀ hθ, DzTw.isCusp_twFD τ χ₀ hτ, DzTw.char_twFD K hK hn χ₀ θ τ hθτ, ?_,
    Sigma.ext rfl (heq_of_eq (clTwist_cl σ _ _).symm)⟩
  obtain ⟨φ, hφ0, hφ⟩ := hσ
  refine ⟨φ, hφ0, fun k v => ?_⟩
  show φ ((((detChar (Fin n) χ₀ (red g n k)) : ℂˣ) : ℂ) • τ.ρ (red g n k) v) =
    (((detChar (Fin n) χ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k))) : ℂˣ) : ℂ) •
      σ.ρ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n k)) (φ v)
  rw [map_smul, hφ k v, detChar_apply, detChar_apply, hdet k, MonoidHom.comp_apply]
end DiscreteGroups.sglob.DzType
