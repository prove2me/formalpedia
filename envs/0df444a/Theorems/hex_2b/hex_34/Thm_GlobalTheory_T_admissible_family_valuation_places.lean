-- Prove2me | Theorems.hex_2b.hex_34.Thm_GlobalTheory_T_admissible_family_valuation_places
-- name    : GlobalTheory.T.admissible_family_valuation_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:10:43.68106+00:00
-- url     : https://prove2.me/theorems/2b341bc5-fb3e-5ccf-96a4-877b5c995ab7
-- title:
--   T: admissible family valuation places
-- statement:
--   The T construction uses the admissible family valuation places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleFamilyValuationPlaces.lean#L66-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleFamilyValuationPlaces.lean#L66-L132

import Mathlib
import Mathlib
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfLnSymUpdateSubLe
import Definitions.hex_1c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverInducedMetricsArith
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Definitions.hex_77.hex_af.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PairMain
import Definitions.hex_84.hex_e6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmpMain
import Definitions.hex_9a.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_NormsGiveRationalSections
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleFamilyValuationPlaces
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_LineNorm_Add_GivenBy_tens
import Theorems.hex_06.hex_52.Thm_GlobalTheory_LocM_Diag_isLocallyNoetherian
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_Weight_SemiPos_tens
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.LocM
open GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open GlobalTheory.PairTerm
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_family_valuation_places : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.RegularAlteration → ∀ (D : D7) (O : Setup D)
    (x : ToroidalCompactificationData O.s) (P : PolOf x O.Φ), O.CoreWith x P → ∀ (p : ℕ) [Fact p.Prime]
    (W : Formalism.L2.Geo.PlL D p → ValuationSubring ℂ) (hW : ∀ la, (p : ℂ) ∈ (W la).nonunits),
    (∀ la (x : D.what₂.LL), D.what₂.embLL x ∈ W la ↔ IsDedekindDomain.HeightOneSpectrum.valuation D.what₂.LL la.1 x ≤ 1) →
    ∀ (z : ∀ la, AdmAt O.S O.κ (Fact.out : p.Prime) (hW la)) (Sx : Finset ℕ) (R : ℝ), 2 ≤ R →
    ∀ (l : Ln O.S.Dw) (ν : Fin (dimFl D.what₂.Tau O.N) → Bool × Ln O.S.Dw) (V : ∀ c : O.s.Comp, Cover (O.var c))
      (L' : ∀ c, Bool ⊕ Fin (dimFl D.what₂.Tau O.N) → HermLB (V c).p) (m : O.s.Comp → ℕ+),
      (∀ c i, Norms (V c) (L' c i)
        (fun y => genAt (adlOf (O.Φ.C c) (metsOf x O.Φ c) (wOf (ArIn.ind Sx) p R l ν i)).D y ^ (m c : ℕ))
        (fun σ y => (m c : ℕ) * lnAdl (adlOf (O.Φ.C c) (metsOf x O.Φ c) (wOf (ArIn.ind Sx) p R l ν i)) σ y)
        (fun v e y => (m c : ℕ) * (adlOf (O.Φ.C c) (metsOf x O.Φ c) (wOf (ArIn.ind Sx) p R l ν i)).lg v e y)) →
    ∀ (r : ∀ c, ((L' c (.inl false)).tens (L' c (.inl true)).dual).B.ι → (V c).X.functionFieldˣ)
      (hr : ∀ c, IsRatSec ((L' c (.inl false)).tens (L' c (.inl true)).dual).B (r c)),
      (∀ c, RatNorms (V c) ((L' c (.inl false)).tens (L' c (.inl true)).dual) (r c) (fun v e y => (m c : ℕ) *
        ((adlOf (O.Φ.C c) (metsOf x O.Φ c) (wOf (ArIn.ind Sx) p R l ν (.inl false))).lg v e y -
          (adlOf (O.Φ.C c) (metsOf x O.Φ c) (wOf (ArIn.ind Sx) p R l ν (.inl true))).lg v e y))) →
    ∀ la : Formalism.L2.Geo.PlL D p,
      ∑ c, (∑ᶠ y, if LiesOverPl (V c) la.1 y then (haveI := (V c).ar.isLocallyNoetherian;
          ((((L' c (.inl false)).tens (L' c (.inl true)).dual).div (hr c)).mult y : ℝ)) *
            vertNum p (V c) (dimFl D.what₂.Tau O.N) (fun j => L' c (.inr j)) y else 0) /
        (((V c).deg : ℝ) * ((m c : ℕ) : ℝ) ^ (dimFl D.what₂.Tau O.N + 1) * (Module.finrank ℚ D.what₂.LL : ℝ)) =
      Formalism.L2.Geo.wtL D p la * ((((ithOf Fact.out (hW la) (z la).Z (dimFl D.what₂.Tau O.N)).capDeg
                (vdiv Fact.out (hW la) _ _ _ (lnId (z la) Fact.out (hW la) l))
                (∏ i, (lnLB (z la) (ν i).1 (ν i).2).c1) : ℚ) : ℝ) / (cov (z la) : ℝ)) := by sorry
