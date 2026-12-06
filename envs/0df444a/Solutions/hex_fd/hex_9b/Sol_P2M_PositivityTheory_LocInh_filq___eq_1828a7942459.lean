-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_filq___eq_1828a7942459
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:19.401828+00:00
-- url     : https://prove2.me/submissions/b9abe71e-e3ac-46af-87e1-e0f6619cfd2b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_21.hex_66.Thm_PositivityTheory_LocInh_filq_tie_fil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_cc.Thm_PositivityTheory_LocInh_tie_fil_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (T : LocTied6 l P AI) (J : ThetaL P AI) {x : P.R.BdR} {y : Per6.BdRp l}
    (h : T.eD x = algebraMap (Per6.BdRp l) (Per6.BdR l) y) {z : Om l}
    (hz : Per6.θD l y = (z : ℂ_[l])) : J.θ x = (z : ℂ_[l]) := by
  obtain ⟨v, hv, hθ⟩ := T.om z
  have hd : T.eD (x - algebraMap (Om l) P.R.BdR z) =
      algebraMap (Per6.BdRp l) (Per6.BdR l) (y - v) := by
    rw [map_sub, map_sub, h, hv]
  have h0 := (tie_fil_zero T (botExt l) _).2 ⟨_, hd⟩
  have h0' := (tie_fil_zero T (botExt l) _).2 ⟨_, hv⟩
  have h1 : x - algebraMap (Om l) P.R.BdR z ∈ (P.PD (botExt l)).Fil 1 :=
    (filq_tie_fil T (botExt l) 1 hd).2 (by
      rw [pow_one, RingHom.mem_ker, map_sub, hz, hθ, sub_self])
  have h2 := J.θ_add _ h0 _ h0'
  rwa [sub_add_cancel, (J.θ_ker _ h0).2 h1, zero_add, J.θ_Om] at h2
end PositivityTheory.LocInh
