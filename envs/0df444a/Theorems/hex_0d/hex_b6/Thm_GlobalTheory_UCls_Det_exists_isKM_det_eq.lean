-- Prove2me | Theorems.hex_0d.hex_b6.Thm_GlobalTheory_UCls_Det_exists_isKM_det_eq
-- name    : GlobalTheory.UCls.Det.exists_isKM_det_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:28:24.30258+00:00
-- url     : https://prove2.me/theorems/0db60c44-07c5-42e1-9c77-666cb2e57a07
-- title:
--   Det: exists is KM det eq
-- statement:
--   The Det construction uses the exists is KM det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L391-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L391-L396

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

theorem GlobalTheory.UCls.Det.exists_isKM_det_eq : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (r M : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 1 ≤ r → 1 ≤ M → SelfDualLat G Λ → ∀ k : RA (maximalRealSubfield E) E, IsTA (IsCMField.complexConj E) k → (∃ y ∈ hat1 (maximalRealSubfield E) {x : E | IsIntegral ℤ x}, k - 1 = M • y) → ∃ g, IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) M g ∧ g.det = k := by sorry
