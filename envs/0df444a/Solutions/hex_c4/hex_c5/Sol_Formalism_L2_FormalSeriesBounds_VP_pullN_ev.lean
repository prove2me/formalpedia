-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pullN_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:35:14.135156+00:00
-- url     : https://prove2.me/submissions/c30ced8c-949a-44c2-80a0-019b006af1bb

import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_9e.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffSinglePointZero
import Theorems.hex_61.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_expAll
import Theorems.hex_0d.hex_76.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pullPt
import Theorems.hex_85.hex_25.Thm_Formalism_L2_FormalSeriesBounds_VP_constantCoeff_single_point_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_f7.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
variable (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o))
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {n : ℕ} (b : Fin n) (F : PS C 1 dd) :
    pullN Y p (ev (n := n) ![pt C dd b] F) = rowOf b (pull1 Y p F) := by
  unfold pullN ev pull1
  rw [VP.subst_subst (constantCoeff_single_point_zero b) (cc_pullPt Y p)]
  rw [show rowOf b (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) F) =
      MvPowerSeries.subst (fun w : WVO I => (MvPowerSeries.X (b, w) : MvPowerSeries (Fin n × WVO I) C))
        (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) F) from rfl]
  rw [VP.subst_subst (fun q : Fin 1 × Fin dd => cc_expAll Y p q.2) (fun _ => MvPowerSeries.constantCoeff_X _)]
  congr 1
  funext q
  rw [Matrix.cons_val_fin_one, show pt C dd b q.2 = (MvPowerSeries.X (b, q.2) : PS C n dd) from rfl,
    VP.subst_X (cc_pullPt Y p)]
  rfl
end Formalism.L2.FormalSeriesBounds.VP
