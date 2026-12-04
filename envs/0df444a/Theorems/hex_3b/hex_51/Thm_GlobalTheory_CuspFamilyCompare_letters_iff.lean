-- Prove2me | Theorems.hex_3b.hex_51.Thm_GlobalTheory_CuspFamilyCompare_letters_iff
-- name    : GlobalTheory.CuspFamilyCompare.letters_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:06:52.171178+00:00
-- url     : https://prove2.me/theorems/3b51dd08-1dfa-5adf-9cd0-7228915c29ab
-- title:
--   Cusp Family Compare: letters iff
-- statement:
--   The Cusp Family Compare construction uses the letters iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InputExistsOfMemberExists.lean#L687-L735
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InputExistsOfMemberExists.lean#L687-L735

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
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
variable {D : D7} {T : Core D} {j : ℕ}
variable {n' : ℕ} {La c₁ : ℝ}

theorem GlobalTheory.CuspFamilyCompare.letters_iff (o : MonomialNorms.CMObj T j) (d : ArcDatumAt T j o.fld) (ξ : Module.Dual ℤ d.a.D₀.X)
    (ψ : letI := T.Q.H.starRing; d.a.D₀.P.A.left ⟶ o.xB.P.A.left) (φ₀ : d.a.D₀.P.A.left ⟶ o.abB.A.left)
    (hφ : letI := T.Q.H.starRing; ψ ≫ o.φB = φ₀)
    (h₀ : IsPullback φ₀ d.a.D₀.P.A.hom o.abB.A.hom (gmap o.fld))
    (hΨ : letI := T.Q.H.starRing; o.φΨg ≫ o.AΨ.A.hom = o.xΨ.P.A.hom ≫ gmap o.fld)
    (h' : letI := T.Q.H.starRing; o.φ'g ≫ o.A'.A.hom = o.x'.P.A.hom ≫ gmap o.fld) :
    letI := T.Q.H.starRing
    (∃ s : ∀ Z : Over (Sp o.fld), (Z ⟶ d.a.D₀.P.A) → Out.GtPt d.a.D₀ Z, MonomialNorms.IsSectionOver d.a.D₀ n' s ∧
      (∀ (τ : D.host.E →+* ℂ) (h : τ (T.Q.H.rt : D.host.E) = T.Q.H.rt0),
        ∃ ε : Option (Fin ((T.Q.Dw j).p - 1)) ≃ Fin ((T.Q.Dw j).mult τ),
          MonomialNorms.IsTorusTangent (D₀ := d.a.D₀) (d.e τ (ε none))
            (fun χ => labK T.Q.c o.fld (conjEmb τ) (MonomialNorms.pairE ξ χ)) ∧
          ∀ i, MonomialNorms.IsEtaLetter n' s o.xΨ o.φΨg φ₀ (o.φΨ i) (o.xΨ.v (o.τΨ.symm ⟨τ, h⟩)) (d.e τ (ε (some i)))) ∧
      ∀ (τ : D.host.E →+* ℂ) (h : τ (T.Q.H.rt : D.host.E) ≠ T.Q.H.rt0),
        ∃ ε : Option (Fin ((T.Q.Dw j).q - 1)) ≃ Fin ((T.Q.Dw j).mult τ),
          MonomialNorms.IsTorusTangent (D₀ := d.a.D₀) (d.e τ (ε none))
            (fun χ => labK T.Q.c o.fld (conjEmb τ) (MonomialNorms.pairE ξ χ)) ∧
          ∀ i, MonomialNorms.IsEtaLetter n' s o.x' o.φ'g φ₀ (o.φ' i) (o.x'.v (o.τ'.symm ⟨τ, h⟩)) (d.e τ (ε (some i)))) ↔
      SemisimplePairingSeparation.AreLetters n' o d.a ψ ξ d.e := by sorry
