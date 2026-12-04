-- Prove2me | Theorems.hex_46.hex_b2.Thm_GlobalTheory_AdIsom_transport_gen
-- name    : GlobalTheory.AdIsom.transport_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:01:28.097024+00:00
-- url     : https://prove2.me/theorems/46b2e711-103b-5583-9611-206d1860db1f
-- title:
--   Ad Isom: transport gen
-- statement:
--   The Ad Isom construction uses the transport gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGLOfIsVecBasisAt.lean#L104-L121

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
open Formalism.UG
variable {A : Type} [CommRing A]

theorem GlobalTheory.AdIsom.transport_gen (S : Subring A) (σ : A →+* A) {m k : ℕ} (h : m = k) (n : ℕ) (J : Matrix (Fin m) (Fin m) A)
    (J' : Matrix (Fin k) (Fin k) A) (β : GL (Fin m) A) (β' : GL (Fin k) A) (h1 : cT σ β.val * J * β.val = 1)
    (h2 : cT σ β'.val * J' * β'.val = 1) :
    ∃ x : Matrix (Fin k) (Fin m) A, Function.Bijective (x.mulVec : (Fin m → A) → (Fin k → A)) ∧
      (∀ a b, hform σ J' (x *ᵥ b) (x *ᵥ a) = hform σ J b a) ∧
      (∀ a, (∀ i, ((β⁻¹).val *ᵥ a) i ∈ S) ↔ ∀ i, ((β'⁻¹).val *ᵥ (x *ᵥ a)) i ∈ S) ∧
      x * (β.val * idM A m n) = β'.val * idM A k n := by sorry
