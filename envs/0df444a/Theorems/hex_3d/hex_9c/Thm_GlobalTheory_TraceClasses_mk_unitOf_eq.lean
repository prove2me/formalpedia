-- Prove2me | Theorems.hex_3d.hex_9c.Thm_GlobalTheory_TraceClasses_mk_unitOf_eq
-- name    : GlobalTheory.TraceClasses.mk_unitOf_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:59.860034+00:00
-- url     : https://prove2.me/theorems/3d9cdbdc-d08e-5f48-9a7d-07c67cb75b74
-- title:
--   Trace Classes: mk unit Of eq
-- statement:
--   The Trace Classes construction uses the mk unit Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L458-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L458-L462

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd

theorem GlobalTheory.TraceClasses.mk_unitOf_eq (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] {t : (plus P)ˣ} {s : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : IsValue (1 ⊗ₜ d) ((s : k ⊗[(maximalRealSubfield E)] plus P) * 1 ⊗ₜ ((t : plus P)⁻¹))) :
    (unitOf P k t : NormClass P k) = s := by sorry
