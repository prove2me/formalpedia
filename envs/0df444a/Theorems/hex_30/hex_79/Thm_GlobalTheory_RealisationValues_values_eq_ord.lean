-- Prove2me | Theorems.hex_30.hex_79.Thm_GlobalTheory_RealisationValues_values_eq_ord
-- name    : GlobalTheory.RealisationValues.values_eq_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:02.738296+00:00
-- url     : https://prove2.me/theorems/3079f2f1-623b-58d7-9b36-cc3f0a0263d0
-- title:
--   Realisation Values: values eq ord
-- statement:
--   The Realisation Values construction uses the values eq ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RealisationValuesEqValuedPointOrders.lean#L213-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RealisationValuesEqValuedPointOrders.lean#L213-L308

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_be.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHoldStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemRangeOfValVLeOne
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrders
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.RealisationValues
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.RealisationValues.values_eq_ord (h1 : 1 ≤ Dw.p + Dw.q) (h2 : ∀ p : ℕ, p.Prime → l.GoodAt p) (h3 : l.A = 1)
    (h : GenFrEx Xo c) (Z : Comp Xo c) (la : HeightOneSpectrum (𝓞 c.F)) (U : CDVR) (ι : Om Z →+* U.Fr)
    {ep : ℕ} (hep : 0 < ep) {Wt : Type} (wa : Wt → (E →+* ℂ) × ℕ → ℕ) (wn : Wt → ℕ)
    (M : Wt → Submodule c.F (Rul Xo c)) (hM : ∀ w, ∀ F : M w, F.1 ∈ sec Xo c (wa w) (wn w))
    (ev : ∀ w, M w → U.Fr) (p : valSet Xo c (trivialClassCondition Xo c) la)
    (hv : ∀ w (F : M w), p.1 F.1 = nval U.V ep (ev w F))
    (hone : ∃ a, vV U.V (ι a) = 1)
    (hrat : ∀ w (F F' : M w), ι (evC h Z F.1) * ev w F' = ι (evC h Z F'.1) * ev w F)
    (hsp : ∀ w (F : M w), ∃ F' : M w, evC h Z F'.1 = evC h Z F.1 ∧ ∀ Z', Z' ≠ Z → evC h Z' F'.1 = 0)
    (hR : ∀ r : Om Z, ∃ w, ∃ F F' : M w, evC h Z F'.1 ≠ 0 ∧ ev w F' ≠ 0 ∧ evC h Z F.1 = r * evC h Z F'.1)
    (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ)
    (hδ : OrdTie h δ (trivialClassCondition Xo c) (fun _ => Unit) (fun _ _ _ _ _ => True)) :
    ReciprocityTheory.ChartRestriction.G.T0.IsNormDiscrete (pullVal U ι) ∧ ReciprocityTheory.ChartRestriction.G.T0.IsOver (K := c.F) (pullVal U ι) la ∧
      ∀ w (F : M w), evC h Z F.1 ≠ 0 → ev w F ≠ 0 ∧ vV U.V (ev w F) =
        ordC (δ Z (pullVal U ι)) (pullVal U ι) (wtZ (wa w) (wn w)) (valC h (wa w) (wn w) F.1 Z) := by sorry
