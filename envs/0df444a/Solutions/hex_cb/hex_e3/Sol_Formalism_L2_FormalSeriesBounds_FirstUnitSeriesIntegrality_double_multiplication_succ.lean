-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:20:52.477512+00:00
-- url     : https://prove2.me/submissions/04bd7a10-82cc-431a-9d69-bf449d9abf6c

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
theorem _root_.solution (G : FGLaw C dd) (n : ℕ) (i : Fin dd) :
    mm2 G (n + 1) i = ev ![mm2 G n, pt C (n := 2) dd 0] (G.F i) := by
  have h1 : Z0 (![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) := fun k j => by fin_cases k; exact z0_pt 0 j
  have h2 : Z0 (![mulL G.F n, pt C dd 0] : Fin 2 → Pt C 1 dd) := fun k j => by
    fin_cases k
    · exact multiplication_constantCoeff_zero G n j
    · exact z0_pt 0 j
  show ev ![pt C (n := 2) dd 0] (ev ![mulL G.F n, pt C dd 0] (G.F i)) = _
  rw [ev_ev h2 h1]
  congr 1
  funext k j
  fin_cases k
  · rfl
  · exact ev_X h1 0 j
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
