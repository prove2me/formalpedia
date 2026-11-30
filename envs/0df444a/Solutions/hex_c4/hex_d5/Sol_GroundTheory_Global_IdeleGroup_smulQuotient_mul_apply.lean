-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.smulQuotient_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:04:36.136055+00:00
-- url     : https://prove2.me/submissions/14f7b19e-9e3a-4a3c-a41a-1daf67e62f79

import Mathlib
import Definitions.hex_6a.hex_c4.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleAction
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_32.hex_26.Def_GroundTheory_GlobalFields_ComplexMultiplication_IdeleActionQuotient
import Theorems.hex_ee.hex_14.Thm_GroundTheory_Global_IdeleGroup_smulQuotient_mk_eq_mk_iff
import Theorems.hex_f6.hex_61.Thm_GroundTheory_Global_IdeleGroup_mul_mem_localIdeal_smul
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero FractionalIdeal
open scoped NumberField.AdeleRing nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.IdeleGroup
local notation "𝓘" => (FractionalIdeal (𝓞 K)⁰ K)ˣ
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (s t : IdeleGroup K) (I : 𝓘)
    (q : K ⧸ ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    smulQuotient (s * t) I q =
      Submodule.quotEquivOfEq _ _ (by rw [mul_smul]) (smulQuotient s (t • I) (smulQuotient t I q)) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (smulQuotient t I (Submodule.Quotient.mk x))
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (smulQuotient s (t • I) (Submodule.Quotient.mk y))
  rw [← hy, ← hz, Submodule.quotEquivOfEq_mk, smulQuotient_mk_eq_mk_iff]
  have hy' := (smulQuotient_mk_eq_mk_iff t I x y).1 hy.symm
  have hz' := (smulQuotient_mk_eq_mk_iff s (t • I) y z).1 hz.symm
  intro v
  have h := add_mem (mul_mem_localIdeal_smul s (t • I) v (hy' v)) (hz' v)
  have e : ((finiteProj v (s * t) : (v.adicCompletion K)ˣ) : v.adicCompletion K) *
      (x : v.adicCompletion K) - (z : v.adicCompletion K) =
      (finiteProj v s : v.adicCompletion K) * ((finiteProj v t : v.adicCompletion K) *
        (x : v.adicCompletion K) - (y : v.adicCompletion K)) +
      ((finiteProj v s : v.adicCompletion K) * (y : v.adicCompletion K) -
        (z : v.adicCompletion K)) := by
    rw [map_mul, Units.val_mul]
    ring
  rw [e, mul_smul]
  exact h
end GroundTheory.Global.IdeleGroup
