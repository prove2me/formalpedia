-- Prove2me | solution 1 for GlobalTheory.Ord2.GwIneq.mem_ordZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:43:39.035021+00:00
-- url     : https://prove2.me/submissions/26cfedca-c8a5-4527-a730-5ead23065db0

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable [IsAlgClosure ℚ Ω]
namespace GlobalTheory.Ord2.GwIneq
theorem _root_.solution {c : Coef l} {n : ℕ} {W : R2 Ω l} {hint : ∀ s i j, mat W s i j ∈ c.O} {B : ValuationSubring Ω}
    (f : Dec (F := ℚ) B → Mn c n) :
    f ∈ ordZ c n W hint B ↔ ∃ x : Qn c n, ∀ s : Dec (F := ℚ) B, f s 1 = matQ c n W hint s 1 1 * x - x := Iff.rfl
end GlobalTheory.Ord2.GwIneq
