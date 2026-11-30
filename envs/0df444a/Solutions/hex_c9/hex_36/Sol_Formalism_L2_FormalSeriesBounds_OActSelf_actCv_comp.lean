-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.actCv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:39.161409+00:00
-- url     : https://prove2.me/submissions/d9f172a8-3d80-405a-8678-0724a5e0a8bf

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_72.hex_80.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_uncurry
import Theorems.hex_8a.hex_68.Thm_Formalism_L2_FormalSeriesBounds_eval_single_eq_subst
import Theorems.hex_cf.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_subst_oneVariableUncurry_eq_subst
import Theorems.hex_df.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_subst_singlePointUncurry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (f : PS C 1 dd) :
    alongCv (actCv Y β γ) (un1 f) = alongCv γ (un1 (ev (n := 1) ![Y.B.A.act β] f)) := by
  have hφ0 : ∀ j, constantCoeff (Y.B.A.act β j) = 0 := Y.B.A.const β
  have hφu0 : ∀ j, constantCoeff (un1 (Y.B.A.act β j)) = 0 := fun j => by rw [constantCoeff_uncurry, hφ0 j]
  have hSγ : HasSubst γ := hasSubst_of_constantCoeff_zero fun j => (hγ j).1
  unfold actCv alongCv
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hφu0) hSγ]
  congr 1
  rw [subst_singlePointUncurry hφu0, eval_single_eq_subst, subst_oneVariableUncurry_eq_subst (b := fun p : Fin 1 × Fin dd => Y.B.A.act β p.2) (fun p => hφ0 p.2)]
end Formalism.L2.FormalSeriesBounds.OActSelf
