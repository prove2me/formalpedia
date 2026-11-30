-- Prove2me | solution 1 for Formalism.L2.G.stdSub_placesConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:50.96902+00:00
-- url     : https://prove2.me/submissions/16452a75-3e00-4c0d-b4e5-590da655e832

import Definitions.hex_fc.hex_2f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_HostPlacesWeight
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
variable {p n' : ℕ} {W Qq Os Ks O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing Os] [IsDomain Os] [IsDiscreteValuationRing Os] [Field Ks] [Algebra Os Ks]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ιs : Qq →+* Ks} {σ : Qq ≃+* Qq} {js : W →+* Os} {ws : Os}
namespace Formalism.L2.G
theorem _root_.solution (h : UnramifiedQuadraticSetting p n' W Qq Os Ks ιs σ js ws) (X : ExtOf Os Ks O Kf) (nV m r : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v))
    (v : Fin (placesConst (setting_ext h X) nV m r lam0 dom).nV) :
    ∃ (Os' Ks' : Type) (_ : CommRing Os') (_ : IsDomain Os') (_ : IsDiscreteValuationRing Os') (_ : Field Ks')
      (_ : Algebra Os' Ks') (ιs' : (placesConst (setting_ext h X) nV m r lam0 dom).Qq v →+* Ks')
      (js' : (placesConst (setting_ext h X) nV m r lam0 dom).W v →+* Os') (ws' : Os')
      (φ : Os' →+* O) (φK : Ks' →+* Kf),
      (∀ x : Os', φK (algebraMap Os' Ks' x) = algebraMap O Kf (φ x)) ∧ φ.Finite ∧
      UnramifiedQuadraticSetting p ((placesConst (setting_ext h X) nV m r lam0 dom).n' v)
        ((placesConst (setting_ext h X) nV m r lam0 dom).W v) ((placesConst (setting_ext h X) nV m r lam0 dom).Qq v)
        Os' Ks' ιs' ((placesConst (setting_ext h X) nV m r lam0 dom).σ v) js' ws' ∧
      φK.comp ιs' = (placesConst (setting_ext h X) nV m r lam0 dom).ι v ∧
      φ.comp js' = (placesConst (setting_ext h X) nV m r lam0 dom).j v ∧
      φ ws' = (placesConst (setting_ext h X) nV m r lam0 dom).w :=
  ⟨Os, Ks, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ιs, js, ws, X.φ, X.φK,
    X.comm, X.fin, h, rfl, rfl, rfl⟩
end Formalism.L2.G
