-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.comp1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:31.699952+00:00
-- url     : https://prove2.me/submissions/4b8da6e6-5dd9-4c1c-98ed-5ffc5c650e9f

import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Theorems.hex_3a.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace TendsS
theorem _root_.solution {n : ℕ} {φ : ℕ → Pt C 1 dd} {Φ : Pt C 1 dd} {b : ℕ → Pt C n dd} {B : Pt C n dd}
    (hb0 : ∀ k i, constantCoeff (b k i) = 0) (hB0 : ∀ i, constantCoeff (B i) = 0)
    (hφ : ∀ i, TendsS V (fun k => φ k i) (Φ i)) (hb : ∀ i, TendsS V (fun k => b k i) (B i)) (i : Fin dd) :
    TendsS V (fun k => comp1 (φ k) (b k) i) (comp1 Φ B i) :=
  TendsS.ev (fun k => z0_1 _ (hb0 k)) (z0_1 _ hB0)
    (fun j i' => by rw [Fin.fin_one_eq_zero j]; exact hb i') (hφ i)
end TendsS
end Formalism.L2.FormalSeriesBounds.RowTiePE0
