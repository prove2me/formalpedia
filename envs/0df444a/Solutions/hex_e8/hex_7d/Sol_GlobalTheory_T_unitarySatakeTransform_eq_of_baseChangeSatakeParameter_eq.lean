-- Prove2me | solution 1 for GlobalTheory.T.unitarySatakeTransform_eq_of_baseChangeSatakeParameter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:07.826723+00:00
-- url     : https://prove2.me/submissions/26c9b9e6-da0b-4dc3-90ce-9fca80b7e271

import Mathlib
import Definitions.hex_91.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParame
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_37.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySatakeTransformEqOfBaseChangeSatakeParameStatement
import Theorems.hex_c1.hex_8d.Thm_GlobalTheory_SatBc_satU_eq_of_bcParam_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q n : ℕ), IsUnramInv ϖ σ q → ∀ α α' : Fin (n / 2) → ℂˣ, GlobalTheory.LGrp.bcParam n α = GlobalTheory.LGrp.bcParam n α' → ∀ φ ∈ Hecke ℂ (KU σ n), SatU ϖ q φ (fun i => (α i : ℂ)) = SatU ϖ q φ (fun i => (α' i : ℂ)) := by
  first | exact @GlobalTheory.SatBc.satU_eq_of_bcParam_eq | exact GlobalTheory.SatBc.satU_eq_of_bcParam_eq | (intros; apply GlobalTheory.SatBc.satU_eq_of_bcParam_eq <;> assumption)
end _root_.GlobalTheory.T
