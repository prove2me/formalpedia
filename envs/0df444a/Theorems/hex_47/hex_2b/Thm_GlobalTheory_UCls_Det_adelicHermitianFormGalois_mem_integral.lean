-- Prove2me | Theorems.hex_47.hex_2b.Thm_GlobalTheory_UCls_Det_adelicHermitianFormGalois_mem_integral
-- name    : GlobalTheory.UCls.Det.adelicHermitianFormGalois_mem_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:51.689624+00:00
-- url     : https://prove2.me/theorems/472bda92-a88f-4615-beeb-8d595c600980
-- title:
--   Det: adelic Hermitian Form Galois mem integral
-- statement:
--   The Det construction uses the adelic Hermitian Form Galois mem integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L223-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L223-L237

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.adelicHermitianFormGalois_mem_integral (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E))
    (hL : ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (∑ a, ∑ b, x a * G a b * c (y b))) {x y : Fin n → RA F E}
    (hx : x ∈ hat F L) (hy : y ∈ hat F L) : hermA c G x y ∈ hat1 F {x : E | IsIntegral ℤ x} := by sorry
