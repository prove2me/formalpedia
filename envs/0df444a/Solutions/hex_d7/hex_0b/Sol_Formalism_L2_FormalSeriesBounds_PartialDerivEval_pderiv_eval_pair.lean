-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_eval_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:56:22.533939+00:00
-- url     : https://prove2.me/submissions/32d9c674-5eaf-4af2-a935-a85b5747a25e

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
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
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {a : Fin 2 → Pt R n d} (ha : Z0 a) (f : PS R 2 d) (q : Fin n × Fin d) :
    pderiv R q (ev a f) = ∑ j, ev a (pderiv R ((0 : Fin 2), j) f) * pderiv R q (a 0 j) +
      ∑ j, ev a (pderiv R ((1 : Fin 2), j) f) * pderiv R q (a 1 j) := by
  unfold ev
  rw [Formalism.G.LogCR.pderiv_subst (a := fun p : Fin 2 × Fin d => a p.1 p.2) (fun p => ha p.1 p.2) f q,
    Fintype.sum_prod_type, Fin.sum_univ_two]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
