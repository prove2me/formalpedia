-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.integerUnitsAbove_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:11.993028+00:00
-- url     : https://prove2.me/submissions/bc3e57f0-a0f4-49b8-9e61-8337e3bf6c69

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
import Theorems.hex_61.hex_1a.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L)
    (z : (w : PlacesOver L v) → (w.1.adicCompletionIntegers L)ˣ) (w : PlacesOver L v) :
    ((((σ • z) (σ • w) : ((σ • w).1.adicCompletionIntegers L)ˣ) :
      (σ • w).1.adicCompletionIntegers L) : (σ • w).1.adicCompletion L) =
      galEquiv v σ w.1 (σ • w).1 rfl ((z w : w.1.adicCompletionIntegers L) :
        w.1.adicCompletion L) := by
  rw [← coe_integerUnitsAboveIncl_apply, integerUnitsAboveIncl_smul, finiteUnitsAbove_smul_apply,
    coe_integerUnitsAboveIncl_apply]
end GroundTheory.Global.IdeleGroup
