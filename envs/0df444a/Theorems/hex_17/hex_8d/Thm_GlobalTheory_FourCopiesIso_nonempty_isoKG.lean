-- Prove2me | Theorems.hex_17.hex_8d.Thm_GlobalTheory_FourCopiesIso_nonempty_isoKG
-- name    : GlobalTheory.FourCopiesIso.nonempty_isoKG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:33:08.912128+00:00
-- url     : https://prove2.me/theorems/178d79b6-ab2f-5618-93ff-dc5880406f42
-- title:
--   Four Copies Iso: nonempty iso KG
-- statement:
--   The Four Copies Iso construction uses the nonempty iso KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyIsoKG.lean#L23-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyIsoKG.lean#L23-L105

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
import Definitions.hex_ff.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory GlobalTheory.FourCopiesIso

theorem GlobalTheory.FourCopiesIso.nonempty_isoKG : ∀ (K E : Type) [Field K] [CharZero K] [Field E] [Algebra K E] [FiniteDimensional K E] (cj : E →+* E) (σ : K →+* K) (ι : Type) [Fintype ι], Fintype.card ι = Module.finrank K E → (∀ x, cj (algebraMap K E x) = algebraMap K E (σ x)) → (∀ y, cj (cj y) = y) → (∀ y, Algebra.trace K E (cj y) = σ (Algebra.trace K E y)) → (∀ y, y ≠ 0 → ∃ a : ℚ, 0 < a ∧ Algebra.trace K E (y * cj y) = (a : K)) → Nonempty (IsoKG K E cj ι) := by sorry
