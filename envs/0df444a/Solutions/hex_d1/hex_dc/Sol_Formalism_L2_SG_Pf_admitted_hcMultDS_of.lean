-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.hcMultDS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:07.719949+00:00
-- url     : https://prove2.me/submissions/7f328f95-dc31-40df-b7c4-56d8ff076b53

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_c3.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_HcMultDSOfAll
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_BridgeCSchur_fdeg_of_DS
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.L2.SG.Pf.admitted
theorem _root_.solution (h0 : SmoothVectorsDense) (h1 : CalculusOnSmoothVectors) (hc : CasScalarStatement) (h4 : CasimirScalarBounded)
    (h5 : CompactDerivativesBounded) (h6 : SmallMotionNeighbourhood) (h7 : FormalDegreeFiniteDim) : HCMultDS := by
  intro n ε lam H _ _ _ σ hDS S hfd hst
  have hσ : IsURepOn (UJset ε) σ := hDS.2.2.1
  have hirr : IsIrredOn (UJset ε) σ := hDS.2.2.2.1
  haveI : Nontrivial H := hDS.2.1
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  obtain ⟨d, hd⟩ := Formalism.MainNotions.BridgeCSchur.fdeg_of_DS lam σ hDS
  have hC : Calc ε σ (Vsub ε hσ w) := h1 n ε H σ hσ w
  obtain ⟨c, hcs⟩ := hc n ε H σ hσ hirr w hw
  obtain ⟨C, hK⟩ := h5 n ε H σ hσ S hfd hst
  obtain ⟨C', hb⟩ := h4 n ε H σ _ hC c hcs (isoK ε σ S) C hK
  obtain ⟨U, hU, hn⟩ := h6 n ε H σ _ hC (isoK ε σ S) C' hb (h0 n ε H σ hσ hirr w hw S hfd hst)
  exact h7 n ε H σ hσ d hd (isoK ε σ S) U hU hn
end Formalism.L2.SG.Pf.admitted
