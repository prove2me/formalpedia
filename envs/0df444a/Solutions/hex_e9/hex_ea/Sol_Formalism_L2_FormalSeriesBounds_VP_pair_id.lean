-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pair_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:49:34.479211+00:00
-- url     : https://prove2.me/submissions/ee93bd2a-ea0d-40a9-9adb-6b9ed61ac3f0

import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Theorems.hex_35.hex_74.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_add
import Theorems.hex_40.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_VP_second_partial_law_at_points
import Theorems.hex_78.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_add
import Theorems.hex_7d.hex_d0.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_one
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_e6.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VP_ad_at
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_c1.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VP_sy_at
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
namespace VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
private theorem hasSubst_of_Z0 {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) : MvPowerSeries.HasSubst a := by
  first
  | exact MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  | exact ⟨fun s => by rw [ha s]; exact IsNilpotent.zero, fun d => Set.toFinite _⟩
variable (Y : FBChart C V O dd)
section Subst
variable [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
  {u v : Fin dd → MvPowerSeries τ C} (hu : ∀ i, MvPowerSeries.constantCoeff (u i) = 0)
  (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0)
end Subst
section Three
variable {a b c : Fin dd → MvPowerSeries τ C} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
  (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0)
include ha hb hc
end Three
private theorem constantCoeff_actAt_eq_zero (x : O) {a : Fin dd → MvPowerSeries τ C}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (i : Fin dd) :
    MvPowerSeries.constantCoeff (actAt Y x a i) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_of_Z0 (a := fun q : Fin 1 × Fin dd => a q.2) fun q => ha q.2)
    (fun q => ha q.2) (Y.B.A.const x i)
end VP
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {X Z : Fin dd → MvPowerSeries τ C} (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) :
    mvExp (hAt Y X (actAt Y Y.w0 Z) + hAt Y Z (actAt Y Y.w0 X) - hAt Y X Z) =
      MvPowerSeries.subst (P2 (actAt Y Y.w0 X) Z) Y.B.sy * MvPowerSeries.subst (P2 X Z) (Y.B.ad Y.w0) *
        MvPowerSeries.subst (P3 X (actAt Y Y.w0 Z) (actAt Y (star Y.w0) Z)) Y.B.ph2 := by
  have hwX := constantCoeff_actAt_eq_zero Y Y.w0 hX
  have hwZ := constantCoeff_actAt_eq_zero Y Y.w0 hZ
  have hbZ := constantCoeff_actAt_eq_zero Y (star Y.w0) hZ
  have hsum : addAt Y (actAt Y Y.w0 Z) (actAt Y (star Y.w0) Z) = Z := by
    rw [← actAt_add Y _ _ hZ, Y.halfIntegralGenerator_add_conj_eq_one, actAt_one Y hZ]
  have h1 : MvPowerSeries.constantCoeff (hAt Y Z (actAt Y Y.w0 X) - hAt Y (actAt Y Y.w0 X) Z) = 0 := by
    rw [map_sub, cc_hAt Y hZ hwX, cc_hAt Y hwX hZ, sub_zero]
  have h2 : MvPowerSeries.constantCoeff (hAt Y (actAt Y Y.w0 X) Z - hAt Y X (actAt Y (star Y.w0) Z)) = 0 := by
    rw [map_sub, cc_hAt Y hwX hZ, cc_hAt Y hX hbZ, sub_zero]
  have h3 : MvPowerSeries.constantCoeff (hAt Y X (actAt Y Y.w0 Z) + hAt Y X (actAt Y (star Y.w0) Z) -
      hAt Y X Z) = 0 := by
    rw [map_sub, map_add, cc_hAt Y hX hwZ, cc_hAt Y hX hbZ, cc_hAt Y hX hZ]
    simp
  have h12 : MvPowerSeries.constantCoeff ((hAt Y Z (actAt Y Y.w0 X) - hAt Y (actAt Y Y.w0 X) Z) +
      (hAt Y (actAt Y Y.w0 X) Z - hAt Y X (actAt Y (star Y.w0) Z))) = 0 := by
    rw [map_add, h1, h2, add_zero]
  have hsy : MvPowerSeries.subst (P2 (actAt Y Y.w0 X) Z) Y.B.sy =
      mvExp (hAt Y Z (actAt Y Y.w0 X) - hAt Y (actAt Y Y.w0 X) Z) := by
    first
    | exact sy_at Y hwX hZ
    | exact sy_at Y
    | exact sy_at
  have had : MvPowerSeries.subst (P2 X Z) (Y.B.ad Y.w0) =
      mvExp (hAt Y (actAt Y Y.w0 X) Z - hAt Y X (actAt Y (star Y.w0) Z)) := by
    first
    | exact ad_at Y hX hZ Y.w0
    | exact ad_at Y Y.w0
    | exact ad_at Y (x := Y.w0)
  rw [hsy, had, second_partial_law_at_points Y hX hwZ hbZ, hsum, ← exp_add h1 h2, ← exp_add h12 h3]
  congr 1
  ring
end Formalism.L2.FormalSeriesBounds.VP
