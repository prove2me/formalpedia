-- Prove2me | Theorems.hex_32.hex_16.Thm_GlobalTheory_PlaneLeftInv_exists_leftInv_of_span
-- name    : GlobalTheory.PlaneLeftInv.exists_leftInv_of_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:33:04.433595+00:00
-- url     : https://prove2.me/theorems/3216921c-6f22-5281-b920-f5a99bd4d921
-- title:
--   Plane Left Inv: exists left Inv of span
-- statement:
--   The Plane Left Inv construction uses the exists left Inv of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLeftInverse.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneLeftInverse.lean#L8-L34

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_73.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneLeftInv

theorem GlobalTheory.PlaneLeftInv.exists_leftInv_of_span {E : Type} [Field E] {d d₁ : ℕ} (hd : d = d₁ + 2) (ι : Matrix (Fin d) (Fin d₁) E)
    (x y : Fin d → E) (S : Set (Fin d → E)) (hS : Submodule.span E S = ⊤)
    (h : ∀ z ∈ S, ∃ (s t : E) (u : Fin d₁ → E), z = s • x + ι *ᵥ u + t • y) :
    ∃ L : Matrix (Fin d₁) (Fin d) E, L * ι = 1 := by sorry
