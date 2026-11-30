-- Prove2me | solution 1 for GlobalTheory.BeProps.subst_jet_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:16:36.487619+00:00
-- url     : https://prove2.me/submissions/95ee8137-7632-4f87-a04a-40d65aba363a

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_BeProps_hasSubst_jet
import Theorems.hex_53.hex_26.Thm_GlobalTheory_BeProps_hasSubst_side

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BeProps
theorem _root_.solution (be : MvPowerSeries (ZMod d) ℂ_[l]) {a : ZMod d → MvPowerSeries (ZMod d × Fin 2) ℂ_[l]}
    {b : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l]} (ha : ∀ s, constantCoeff (a s) = 0)
    (hb : ∀ s, constantCoeff (b s) = 0) (h : ∀ s, subst (jetLogG l d (β := Fin 2)) (a s) = rename (sideEmb d) (b s)) :
    subst (jetLogG l d (β := Fin 2)) (subst a be) = rename (sideEmb d) (subst b be) := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) hasSubst_jet, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hb) hasSubst_side]
  congr 1
  funext s
  rw [h s, rename_eq_subst]
end GlobalTheory.BeProps
