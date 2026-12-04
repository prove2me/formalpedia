-- Prove2me | solution 1 for GlobalTheory.LocOver.SameDC.Lset_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:44.374723+00:00
-- url     : https://prove2.me/submissions/d0929f08-1700-4eae-a5d8-b6d3d2ad764a

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Theorems.hex_ef.hex_e3.Thm_GlobalTheory_LocOver_SameDC_good_perp
import Theorems.hex_95.hex_a6.Thm_GlobalTheory_LocOver_SameDC_good_inv
import Theorems.hex_67.hex_24.Thm_GlobalTheory_LocOver_SameDC_mkW_eq
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_74.hex_d3.Thm_GlobalTheory_HL_CoordTerm_mkW_eq
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_LocOver_TermOver_mem_img
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_StdLatInner_mkW_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.LocOver.SameDC
theorem _root_.solution {r : ℕ} {f : Fin (r + 1) → V} {u : V ≃ₗ[E] V} (hX : H.X f ≤ H.perp (H.X f))
    (hu : Good H (H.X f) u) (Λ : Submodule M.L.O V) : H.Lset (img u Λ) f = H.Lset Λ f := by
  have hu' := good_inv H hX hu
  ext w
  constructor
  · rintro ⟨x, hxΛ, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (TermOver.mem_img u Λ x).1 hxΛ
    have hyp : y ∈ H.perp (H.X f) := by
      have := good_perp H hX hu' (x : V) x.2
      rw [← hyx] at this
      change u.symm (u y) ∈ _ at this
      rwa [LinearEquiv.symm_apply_apply] at this
    refine ⟨⟨y, hyp⟩, hy, (mkW_eq H _ _ ?_).symm⟩
    change (x : V) - y ∈ _
    rw [← hyx]
    exact hu.2 y hyp
  · rintro ⟨y, hyΛ, rfl⟩
    exact ⟨⟨u y, good_perp H hX hu y y.2⟩, (TermOver.mem_img u Λ _).2 ⟨y, hyΛ, rfl⟩,
      mkW_eq H _ _ (hu.2 y y.2)⟩
end GlobalTheory.LocOver.SameDC
