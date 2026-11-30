-- Prove2me | Theorems.hex_0c.hex_13.Thm_GlobalTheory_ValSelf_subst_zero_of_cc
-- name    : GlobalTheory.ValSelf.subst_zero_of_cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:18:10.075731+00:00
-- url     : https://prove2.me/theorems/0c136ded-1c6d-5ad1-84b0-945850e15604
-- title:
--   Val Self: subst zero of cc
-- statement:
--   The Val Self construction uses the subst zero of cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValEqSelf.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValEqSelf.lean#L195-L200

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_ae.hex_b5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAdm
import Definitions.hex_a5.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SCMain
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Definitions.hex_75.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsAdjointIntegralEndOfLadicLimit
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_73.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLadicSeparatingSequenceEmbeddingsStatement
import Definitions.hex_62.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DiagonalSplitStatement
import Definitions.hex_72.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralSeriesFrameEqProdRowsStatement
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEndomorphismPairW0Statement
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEndStatement
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantDerivationsConstantInLogCoordinatesStatement
import Definitions.hex_55.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffDerivationPolynomialEqJetAt0Statement
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetAt0ProdSubstDisjointVariablesStatement
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdmissibleRowsValueEqRowGaugeStatement
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGermEqGaugedFormalGroupLawExpIntegralStatement
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlaceStatement
import Definitions.hex_42.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquarStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValEqSelf
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6a.hex_5b.Thm_GlobalTheory_ActLimit_TendsS_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ValSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {Orb : Type} {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
open MvPowerSeries
variable {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n) {ω : Type} [Fintype ω] (u : ω → Fin 2 × Fin dd → C)
omit [CharZero C]

theorem GlobalTheory.ValSelf.subst_zero_of_cc {σ τ : Type} [Finite σ] {f : MvPowerSeries σ C} (hf : constantCoeff f = 0) :
    subst (fun _ : σ => (0 : MvPowerSeries τ C)) f = 0 := by sorry
