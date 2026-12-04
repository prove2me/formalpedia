-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.builtFrom_of_built
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:12:06.277208+00:00
-- url     : https://prove2.me/submissions/541ca546-764d-4a8f-89d8-ff6a5fa7ce90

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_b3.hex_41.Thm_GlobalTheory_CuspFamilyCompare_separates_iff
import Theorems.hex_2f.hex_9b.Thm_GlobalTheory_CuspFamilyCompare_exists_isSameAV
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_CuspFamilyCompare_trace_cast
import Theorems.hex_3b.hex_51.Thm_GlobalTheory_CuspFamilyCompare_letters_iff
import Theorems.hex_62.hex_91.Thm_GlobalTheory_CuspFamilyCompare_fibre_of_same
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
variable {D : D7} {T : Core D} {j : ℕ}
variable {n' : ℕ} {La c₁ : ℝ}
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution {o : MonomialNorms.CMObj T j} {d : ArcDatumAt T j o.fld} {ξ : Module.Dual ℤ d.a.D₀.X}
    {ν : D.host.E} {φ₀ : d.a.D₀.P.A.left ⟶ o.abB.A.left} (h : MonomialNorms.Built n' La c₁ o d ξ ν φ₀) :
    letI := T.Q.H.starRing
    ∃ ψ χ₀, ψ ≫ o.φB = φ₀ ∧ SemisimplePairingSeparation.ssNu D.host.E T.Q.l.M ξ χ₀ = ν ∧ SemisimplePairingSeparation.BuiltFrom n' La c₁ o d ψ ξ χ₀ := by
  letI := T.Q.H.starRing
  obtain ⟨hg, hx, hφ, hact, -, hrk, hξ, hn, hc, hτ, hsep, htr, hlet, -, harc⟩ := h
  obtain ⟨ψ, hψ, hs⟩ := exists_isSameAV d.a.D₀ d.th o.xB o.φB φ₀ hx hφ
  obtain ⟨χ₀, hν, hsep'⟩ := (separates_iff T.Q.H d.a.be_symm d.a.be_adj _ _).1 hsep
  subst hψ hν
  refine ⟨ψ, χ₀, rfl, rfl, ⟨hn, hg, hs, fun x => (hact x).trans (Category.assoc _ _ _), hrk, hξ, ⟨hc, hτ⟩, hsep',
    (trace_cast _).trans_le htr⟩, ?_, harc⟩
  exact (letters_iff o d ξ ψ _ rfl (fibre_of_same hg hs).1 hg.2.2.2.2.1.1.1.w hg.2.2.2.2.2.1.1.1.w).1 hlet
end GlobalTheory.CuspFamilyCompare
