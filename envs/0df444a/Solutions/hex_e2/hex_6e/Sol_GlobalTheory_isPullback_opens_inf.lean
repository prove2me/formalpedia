-- Prove2me | solution 1 for GlobalTheory.isPullback_opens_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:42.522131+00:00
-- url     : https://prove2.me/submissions/d114b568-8d19-410b-95c1-c82c304a37e3

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_e0.hex_5e.Thm_P2M_GlobalTheory_finitePartLift___cd2ab59ffeba
import Theorems.hex_27.hex_bd.Thm_P2M_GlobalTheory_finitePartMap___41a4a78d82b8
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc (attr := simp)] GlobalTheory.finitePartLift_ι
attribute [reassoc (attr := simp)] GlobalTheory.finitePartMap_ι
attribute [local simp] GlobalTheory.finitePartMap_id

set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [HenselianLocalRing R] {P X Y Z : Scheme.{u}}
namespace GlobalTheory
theorem _root_.solution {a : X ⟶ Z} {b : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y}
    (H : IsPullback p q a b) (U : X.Opens) (V : Y.Opens) (W : P.Opens)
    (hW : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) :
    IsPullback (p.resLE U W (hW.trans_le inf_le_left)) (q.resLE V W (hW.trans_le inf_le_right))
      (U.ι ≫ a) (V.ι ≫ b) := by
  have hr (s : PullbackCone (U.ι ≫ a) (V.ι ≫ b)) : Set.range
      (H.lift (s.fst ≫ U.ι) (s.snd ≫ V.ι) (by simpa using s.condition)) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, hW]
    refine ⟨?_, ?_⟩
    · change p _ ∈ U
      rw [← Scheme.Hom.comp_apply, H.lift_fst]
      exact (s.fst x).2
    · change q _ ∈ V
      rw [← Scheme.Hom.comp_apply, H.lift_snd]
      exact (s.snd x).2
  refine ⟨⟨by simp [H.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ IsOpenImmersion.lift W.ι _ (hr s)) ?_ ?_ ?_⟩⟩
  · intro s
    simp [← cancel_mono U.ι]
  · intro s
    simp [← cancel_mono V.ι]
  · intro s m h₁ h₂
    rw [← cancel_mono W.ι, IsOpenImmersion.lift_fac]
    apply H.hom_ext
    · simp [← h₁]
    · simp [← h₂]
end GlobalTheory
