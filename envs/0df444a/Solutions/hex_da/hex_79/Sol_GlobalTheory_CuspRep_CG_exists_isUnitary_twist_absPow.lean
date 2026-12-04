-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.exists_isUnitary_twist_absPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:26:34.787492+00:00
-- url     : https://prove2.me/submissions/7a3c8bd8-72f7-4044-9479-c769f6169d33

import Mathlib
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_77.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtensionEmbeddingMixedSymmOfIsComplex
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_AbsTwist_exists_norm_eq_exp
import Theorems.hex_b5.hex_7b.Thm_GlobalTheory_CuspRep_CG_absPow_val_apply
import Theorems.hex_f2.hex_9f.Thm_GlobalTheory_CuspRep_CG_absPow_neg_mul
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_f3.hex_4c.Thm_GlobalTheory_CuspRep_Central_exists_hasCentChar
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GroundTheory.Global
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CG
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.Mem.Chr.CharModel GlobalTheory.HeckeGal.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.CG
theorem _root_.solution (π : CG E a) (ha : 1 ≤ a) :
    ∃ (π₀ : CG E a) (t : ℝ), π₀.IsUnitary ∧ π = π₀.twist (absPow E t) := by
  obtain ⟨ω, hω⟩ := GlobalTheory.CuspRep.Central.exists_hasCentChar π
  obtain ⟨c, hc⟩ := GlobalTheory.AbsTwist.exists_norm_eq_exp ω
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  refine ⟨π.twist (absPow E (-(c / a))), c / a, ⟨_, fun x => ?_, hω.twist _⟩, ?_⟩
  · change ‖((ω.1 x : ℂˣ) : ℂ) * ((((absPow E (-(c / a))).1 x) ^ a : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_pow_eq_pow_val, absPow_val_apply, norm_mul, norm_pow, hc x,
      show ((-(c / a) : ℝ) : ℂ) * (logNorm E x : ℂ) = ((-(c / a) * logNorm E x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]
    field_simp
    ring
  · rw [← twist_mul, absPow_neg_mul, twist_one]
end GlobalTheory.CuspRep.CG
