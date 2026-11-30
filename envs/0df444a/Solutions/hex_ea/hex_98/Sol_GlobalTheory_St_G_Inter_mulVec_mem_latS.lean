-- Prove2me | solution 1 for GlobalTheory.St.G.Inter.mulVec_mem_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:17.865151+00:00
-- url     : https://prove2.me/submissions/a7170358-de55-4b63-b5b9-e415e6a9b01f

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Inter
namespace GlobalTheory.St.G.Inter
theorem _root_.solution {F E : Type} [Field F] [CommRing E] [Algebra F E] (R : Type) [CommRing R]
    [Algebra F R] (S : Subring (E ⊗[F] R)) {O : Type} [CommRing O] [Algebra O E] {n k : ℕ}
    (P : Matrix (Fin k) (Fin n) E) (L : Submodule O (Fin n → E)) (M : Submodule O (Fin k → E))
    (h : ∀ x ∈ L, P *ᵥ x ∈ M) (x : Fin n → E ⊗[F] R) (hx : x ∈ latS (F := F) R S L) :
    (P.map (inclE (F := F) R)) *ᵥ x ∈ latS (F := F) R S M := by
  unfold latS at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    refine Submodule.subset_span ⟨P *ᵥ z, h z hz, ?_⟩
    funext i
    exact RingHom.map_mulVec _ _ _ i
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hy
end GlobalTheory.St.G.Inter
