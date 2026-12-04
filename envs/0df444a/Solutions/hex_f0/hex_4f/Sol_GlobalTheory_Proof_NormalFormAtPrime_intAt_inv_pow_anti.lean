-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.intAt_inv_pow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:38.810752+00:00
-- url     : https://prove2.me/submissions/d869cd51-5fc0-4c52-bd0b-7c8ccdf7eb7e

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_f5.hex_36.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Proof.NormalFormAtPrime
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {B B' : ℕ} (h : B ≤ B') {a : E}
    (ha : IntAt P (((qOf P : E) ^ B')⁻¹ * a)) : IntAt P (((qOf P : E) ^ B)⁻¹ * a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := intAt_pow_mul k ha
  have hq := qOf_ne_zero P
  convert this using 1
  field_simp
  ring
end GlobalTheory.Proof.NormalFormAtPrime
