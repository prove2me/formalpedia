-- Prove2me | Theorems.hex_2f.hex_e2.Thm_GlobalTheory_KSExist_exists_kodaira_spencer_map
-- name    : GlobalTheory.KSExist.exists_kodaira_spencer_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:50:39.544385+00:00
-- url     : https://prove2.me/theorems/2fe2d19c-cddf-5e70-ab88-866b6def6368
-- title:
--   KSExist: exists kodaira spencer map
-- statement:
--   The KSExist construction uses the exists kodaira spencer map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/ExistsKodairaSpencerFlagTangent.lean#L15-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/ExistsKodairaSpencerFlagTangent.lean#L15-L63

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_62.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixExists
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_43.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixExistsStatement
import Definitions.hex_e3.hex_1f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsKodairaSpencerFlagTangent
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory GlobalTheory.DeRham GlobalTheory.Cris
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSExist

theorem GlobalTheory.KSExist.exists_kodaira_spencer_map : _root_.GlobalTheory.CovTop.Hypotheses'' → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type)
    [Field K] [Algebra c.F K] (y : FrPt Xo c K) (x' : Sp (DualNumber K) ⟶ Xo.X), 1 ≤ Dw.p + Dw.q →
    GlobalTheory.FlagTan.IsTanX y x' → ∃ M : GlobalTheory.FlagTan.HIx Dw (GlobalTheory.FlagTan.psiSet H) → K,
      GlobalTheory.FlagTan.IsKS (GlobalTheory.FlagTan.psiSet H) y x' M := by sorry
