-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ChG.chi_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:10:51.15935+00:00
-- url     : https://prove2.me/submissions/c12ac480-110c-4393-9876-a3d3c341fd3e

import Definitions.hex_ac.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieChar
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_84.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_MfactMulCoeffMvExpLinF
import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Theorems.hex_9b.hex_19.Thm_Formalism_L2_FormalSeriesBounds_ChG_exp_unique
import Theorems.hex_b9.hex_17.Thm_Formalism_L2_FormalSeriesBounds_ChG_chi_ode
import Theorems.hex_ff.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_ChG_cc_Psi
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.ChG
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
open VP
namespace Formalism.L2.FormalSeriesBounds.ChG
theorem _root_.solution {χ : PS C 1 dd} (hχ : Y.IsChar χ) : Psi Y χ = mvExp (linF (dlogC χ)) := exp_unique (dlogC χ) (Psi Y χ) (cc_Psi Y hχ) (chi_ode Y hχ)
end Formalism.L2.FormalSeriesBounds.ChG
