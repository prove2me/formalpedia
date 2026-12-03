-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqEx.pderiv_eval_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T03:56:26.426014+00:00
-- url     : https://prove2.me/submissions/f9ea02aa-ac2f-4d4f-b04f-96ed563e901b

import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
import Definitions.hex_03.hex_9e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqEx
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst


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
open PartialDerivEval RowTiePCEqM
open Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
theorem _root_.solution {n : ℕ} {a : Fin 1 → Pt C n dd} (ha : Z0 a) (f : PS C 1 dd) (q : Fin n × Fin dd) :
    pderiv C q (ev a f) = ∑ j, ev a (pderiv C ((0 : Fin 1), j) f) * pderiv C q (a 0 j) := by
  unfold ev
  rw [Formalism.G.LogCR.pderiv_subst (a := fun p : Fin 1 × Fin dd => a p.1 p.2) (fun p => ha p.1 p.2) f q,
    Fintype.sum_prod_type, Fin.sum_univ_one]
end Formalism.L2.FormalSeriesBounds.RowTiePCEqEx
