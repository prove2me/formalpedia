-- Prove2me | solution 1 for GlobalTheory.HenQ.Basic.norm_eq_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:42:34.105642+00:00
-- url     : https://prove2.me/submissions/b635d86b-fedd-4447-8364-28c215eda40d

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.HenQ.Basic
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {x : w.adicCompletion K} (h0 : x ≠ 0)
    (hx : x ∈ Formalism.UG.Ov K w) : ∃ k : ℕ, ‖x‖ = ((Ideal.absNorm w.asIdeal : ℝ) ^ k)⁻¹ := by
  have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hle : Valued.v x ≤ 1 := hx
  have he : Valued.v x = ((Multiplicative.ofAdd (Multiplicative.toAdd (WithZero.unzero hv)) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) := by
    rw [ofAdd_toAdd, WithZero.coe_unzero]
  have hm : Multiplicative.toAdd (WithZero.unzero hv) ≤ 0 := by
    rw [he] at hle
    exact_mod_cast hle
  refine ⟨(-Multiplicative.toAdd (WithZero.unzero hv)).toNat, ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow, NNReal.coe_natCast,
    ← zpow_natCast, ← _root_.zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
end GlobalTheory.HenQ.Basic
