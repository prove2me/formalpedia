-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.level_character_eq_conj_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:52:08.309589+00:00
-- url     : https://prove2.me/submissions/82dcf293-ac7d-4f79-970a-b7d4099ba173

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hKL : X.LevelSubgroupNormalized) (κ : X.B.I.Gf) (hκ : κ ∈ X.K2) :
    X.chi2 κ = star (X.B.e κ) * ((X.B.μf X.K2).toReal : ℂ) := by
  have hκ' : κ ∈ K2set X.B.I X.B.g X.e0 X.z0 X.bw := hκ
  have hvol : (X.B.μf X.K2).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hKL.2.2.1.ne', hKL.2.2.2.ne⟩
  have hv : ((X.B.μf X.K2).toReal : ℂ) ≠ 0 := by exact_mod_cast hvol
  rw [X.e_eq κ, if_pos hκ', star_div₀, star_star]
  have hs : star (((X.B.μf (K2set X.B.I X.B.g X.e0 X.z0 X.bw)).toReal : ℝ) : ℂ) =
      (((X.B.μf X.K2).toReal : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hs, div_mul_cancel₀ _ hv]
  rfl
end Formalism.L2.SG.PoincareInHH.Cut
