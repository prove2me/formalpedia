-- Prove2me | Theorems.hex_19.hex_a4.Thm_GlobalTheory_LPositivity_exists_inert_chart
-- name    : GlobalTheory.LPositivity.exists_inert_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:39:55.862227+00:00
-- url     : https://prove2.me/theorems/19a47f76-6a55-5912-a17e-9306f5ea9354
-- title:
--   LPositivity: exists inert chart
-- statement:
--   The LPositivity construction uses the exists inert chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoOneOfSummable.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoOneOfSummable.lean#L192-L197

import Mathlib
import Definitions.hex_e7.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitarySphericalReps
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SatakeTrivialRangeBound
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryConjugateDualStatement
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemilinearEquivPreservesPropertiesStatement
import Definitions.hex_4a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutativeStatement
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSphericalStatement
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitaryStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisaStatement
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGLStatement
import Definitions.hex_67.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisableStatement
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverseStatement
import Definitions.hex_d0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqValueEqOneAtInertPlaceOfRestrictsToQuadraticStatement
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LPositivity
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.UnitarySphericalReps
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {h : w.under (𝓞 F) = v}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GLoc σ J v) V} {B : Multiset ℂˣ}
  (hc : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : Submodule.IsLattice E L) (hd : IsSelfDualAt σ J L v)
include hc hJ hL hd

theorem GlobalTheory.LPositivity.exists_inert_chart (h : w.under (𝓞 F) = v) (hv : IsInertAt F E v w) :
    ∃ c ϖ e, IsUnramInv ϖ c (qV F v) ∧ IsInertChart σ J L h c e ∧ Continuous e ∧ Continuous e.symm := by sorry
