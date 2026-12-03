-- Prove2me | solution 1 for CrystallineSemistableComparison.E.firstChern_family_of_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:14:53.055144+00:00
-- url     : https://prove2.me/submissions/02c31a7e-97d8-42bc-b44d-aa38cabfaae5

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_0e.hex_0b.Thm_CrystallineSemistableComparison_E_isUnit_gb
import Theorems.hex_6c.hex_af.Thm_CrystallineSemistableComparison_E_tCo_cls
import Theorems.hex_47.hex_88.Thm_CrystallineSemistableComparison_E_res_cls
import Theorems.hex_51.hex_a0.Thm_CrystallineSemistableComparison_E_isFirstChern_of_cocycle
import Theorems.hex_6e.hex_6c.Thm_CrystallineSemistableComparison_E_step
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]
namespace CrystallineSemistableComparison.E
theorem _root_.solution (h1 : LineBC) (h2 : LineMap) (h3 : FirstChernCompatibleSystem) (h4 : EtaleFirstChernKummer) (h5 : FKum) (h6 : FRes) (h7 : FUntw) : FirstChernClassFamily :=
  fun E hN l _ H r K M D => (h1 (gb M) M.X (pullback.fst _ _ ≫ pullback.fst _ _) D).elim fun D' a => a.elim fun π hD =>
    (h2 _ D').elim fun L hL =>
      have b := @h3 E.a2 E.a11 l _ D'.Y (gb M) D'.f D'.sm D'.surj (isUnit_gb M) L
      b.2.elim fun x hx => (h7 E hN l H r K M x).elim fun v hv => Exists.intro v (isFirstChern_of_cocycle fun C _ G Λ n =>
        (step h4 h5 h6 E hN H r M D D' π hD L hL n (b.1 n) (x.1 n) (hx n) G Λ).elim fun z c => c.2.elim fun hz e2 =>
          Exists.intro (tCo G n 2 z) (And.intro c.1 (tCo_cls M G n (eFam hN H r K) v z hz
            (res_cls h6 E hN H r M G n (x.1 n) (v.1 n) (hv n) _ e2))))
end CrystallineSemistableComparison.E
