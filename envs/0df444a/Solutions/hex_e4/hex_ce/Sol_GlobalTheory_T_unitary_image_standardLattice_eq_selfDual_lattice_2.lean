-- Prove2me | solution 2 for GlobalTheory.T.unitary_image_standardLattice_eq_selfDual_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:07:42.264599+00:00
-- url     : https://prove2.me/submissions/621c7535-6816-4850-b7a7-51c9a16c8049

import Mathlib
import Definitions.hex_72.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryImageStandardLatticeEqSelfDualLattice
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryImageStandardLatticeEqSelfDualLatticeStatement
import Theorems.hex_28.hex_2e.Thm_GlobalTheory_StdLatImg_eq_img_lamStd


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → (∀ a : Fin r, Fr.f a.castSucc ∈ Λ) → ∀ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f → ∀ n : V ≃ₗ[E] V, IsUnitary H n → (∀ a : Fin r, n (Fr.f a.castSucc) = Fr.f a.castSucc) → (∀ a, n (Fr.es a) ∈ Λ) → (∀ v ∈ H.perp (H.X Fr.f), n v - v ∈ H.X Fr.f) → Λ = img n (Fr.LamStd L) := by
  first | exact @GlobalTheory.StdLatImg.eq_img_lamStd | exact GlobalTheory.StdLatImg.eq_img_lamStd | (intros; apply GlobalTheory.StdLatImg.eq_img_lamStd <;> assumption)
end _root_.GlobalTheory.T
