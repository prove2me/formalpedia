-- Prove2me | solution 1 for GlobalTheory.StepTwo.StartInd.chLoc_mem_bkOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:55.064919+00:00
-- url     : https://prove2.me/submissions/d7cfb2fb-038a-429a-ae8e-a714c2f14cd2

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
import Theorems.hex_f0.hex_fb.Thm_GlobalTheory_StepTwo_StartInd_h1Ch_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X) (i : X.Tw)
variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [Algebra (X.O0 i) Λ] [Algebra (X.O0 i) Λ'] (π : Λ →ₐ[X.O0 i] Λ')
  {κ : GE N →* Λˣ} {κ' : GE N →* Λ'ˣ} (hκ : ∀ g, π (κ g : Λˣ) = (κ' g : Λ'ˣ)) {r : ℕ} (ρ : GE N →* GL (Fin r) (X.O0 i))
  {B : Type} [AddCommGroup B] [Module Λ B] [Module Λ' B] (hs : ∀ (a : Λ) (b : B), a • b = π a • b)
variable [TopologicalSpace B] [DiscreteTopology B]
namespace GlobalTheory.StepTwo.StartInd
theorem _root_.solution (hπ : Function.Surjective π) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (X.l i))
    (y : H1 ((repOn ρ κ B).comp (DecV N v).subtype)) :
    chLoc i π hκ ρ hs v y ∈ bkOn bkP i ρ κ' B v ↔ y ∈ bkOn bkP i ρ κ B v := by
  have : RingHomSurjective (π : Λ →+* Λ') := ⟨hπ⟩
  unfold bkOn
  rw [dif_pos hv, dif_pos hv]
  refine Iff.trans ?_ (Submodule.apply_mem_span_image_iff_mem_span (f := chLoc i π hκ ρ hs v) (h1Ch_bijective _ _ _ _ _).1)
  refine iff_of_eq (congrArg (fun S => chLoc i π hκ ρ hs v y ∈ Submodule.span Λ' S) (Set.ext fun w => ⟨?_, ?_⟩))
  · rintro ⟨z, c, y, b, h1, h2, h3, rfl⟩
    exact ⟨_, ⟨continuousCocycleChangeScalarsBack _ ((repOn ρ κ' B).comp (DecV N v).subtype) (fun g m => repOn_eq i π hκ ρ hs g m) z, c, y, b, h1, h2,
      fun g a => by rw [hs, AlgHom.commutes]; exact h3 g a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, c, y, b, h1, h2, h3, rfl⟩, rfl⟩
    exact ⟨continuousCocycleChangeScalarsBack _ ((repOn ρ κ B).comp (DecV N v).subtype) (fun g m => (repOn_eq i π hκ ρ hs g m).symm) z, c, y, b, h1, h2,
      fun g a => by rw [← π.commutes, ← hs]; exact h3 g a, rfl⟩
end GlobalTheory.StepTwo.StartInd
