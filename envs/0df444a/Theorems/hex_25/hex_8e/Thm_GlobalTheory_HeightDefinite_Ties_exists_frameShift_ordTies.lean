-- Prove2me | Theorems.hex_25.hex_8e.Thm_GlobalTheory_HeightDefinite_Ties_exists_frameShift_ordTies
-- name    : GlobalTheory.HeightDefinite.Ties.exists_frameShift_ordTies
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:00.903621+00:00
-- url     : https://prove2.me/theorems/258e8348-38a1-5e71-b0f3-2a43e4992438
-- title:
--   Ties: exists frame Shift ord Ties
-- statement:
--   The Ties construction uses the exists frame Shift ord Ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdTiesOfPins.lean#L95-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdTiesOfPins.lean#L95-L117

import Mathlib
import Definitions.hex_76.hex_80.Def_Formalism_LocalToGlobal_ProjectiveLattices_NumericalH1Condition
import Definitions.hex_03.hex_9c.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeightF1OfData
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_7b.hex_2f.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotOverAndTriv
import Definitions.hex_5f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFrameShiftFrShFin
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapFgTrdeg
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdTiesOfPins
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightDefinite GlobalTheory.HeightDefinite.Ties
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj

theorem GlobalTheory.HeightDefinite.Ties.exists_frameShift_ordTies : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → l.A = 1 → ∀ [Fintype (Comp Xo c)] (h : GenFrEx Xo c), ∃ δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ, OrdTieQ h δ ∧ OrdTieQZ h δ ∧ (∀ (PY : HeightOneSpectrum (𝓞 c.F) → Type) (lies : ∀ la (T' : CDVR) (ι : c.F →+* T'.Fr), IntFr Xo c T' ι → PY la → Prop), LiesTotal Xo c (trivialClassCondition Xo c) PY lies → OrdTieOn h δ (trivialClassCondition Xo c) PY lies ∧ OrdTie h δ (trivialClassCondition Xo c) PY lies) ∧ ∀ d : ReciprocityTheory.ChartRestriction.G.T0.Data c.F (Comp Xo c) (fun Z => Om Z) (WTZ E) (fun Z => AC Z), DivFin d → FrShFin d δ := by sorry
