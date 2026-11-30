-- Prove2me | Theorems.hex_1f.hex_4a.Thm_GroundTheory_Automorphic_Anisotropic_trHom_invTr
-- name    : GroundTheory.Automorphic.Anisotropic.trHom_invTr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:25.779975+00:00
-- url     : https://prove2.me/theorems/1f4abbd7-005a-5c50-b9d4-e6105837a70e
-- title:
--   Anisotropic: tr Hom inv Tr
-- statement:
--   The Anisotropic construction uses the tr Hom inv Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryHeight.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicUnitaryHeight.lean#L91-L94

import Mathlib
import Definitions.hex_d3.hex_48.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryRes
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K E : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
local notation "𝒩" => Fintype.card (ι × κ)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}
variable (R)
variable {R}

theorem GroundTheory.Automorphic.Anisotropic.trHom_invTr (g : GL ι (R ⊗[K] E)) :
    (trHom b R (inside₂ (R ⊗[K] E) g) : Matrix (Fin 𝒩) (Fin 𝒩) R) = resHom b R ↑g := by sorry
