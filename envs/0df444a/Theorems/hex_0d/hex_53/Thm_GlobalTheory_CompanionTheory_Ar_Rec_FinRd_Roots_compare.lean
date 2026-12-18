-- Prove2me | Theorems.hex_0d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_compare
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:57:15.056943+00:00
-- url     : https://prove2.me/theorems/0d53dcce-391b-57f2-8e2c-1d962aa5c7a3
-- title:
--   Roots: compare
-- statement:
--   The Roots construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameDegreeBound.lean#L59-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameDegreeBound.lean#L59-L100

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_df.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrCoordRatioValueStatement
import Definitions.hex_b8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializationCoordRatioValueStatement
import Definitions.hex_dc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangularStatement
import Definitions.hex_16.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginRootIndexBoundStatement
import Definitions.hex_78.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameLocalBoundStatement
import Definitions.hex_49.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameRelayBoundStatement
import Definitions.hex_59.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrLieModelLatticeStatement
import Definitions.hex_7c.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TriangularSpanCoeffRatioStatement
import Definitions.hex_c1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteResidueAbsoluteValueStatement
import Definitions.hex_92.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompleteDvrBoundStatement
import Definitions.hex_94.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameArchimedeanStatement
import Definitions.hex_76.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedeanStatement
import Definitions.hex_b6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameCombinedStatement
import Definitions.hex_a1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameTotalBoundStatement
import Definitions.hex_c7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameHeightEstimateStatement
import Definitions.hex_9f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameDegreeBound
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_55.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_compare
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_TransferCompare_compare
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_50.hex_14.Thm_PositivityTheory_HtPt_Mh_emb
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.compare : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (SS : Finset ℕ) (RM : Top.RootModel (CMType H) (Dw.p + Dw.q)) (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys) (Or : RootOrigin Y SS RM Fx) (Fr : Small.GenFrame Or) (A : Subring RM.Ω) (p : ℕ) [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p) (ev : A →+* PadicAlgCl p), z ∈ Small.algPts p (mCoordIdeal RM.y) → (∀ x : A, Small.HasVal RM.y 0 (x : RM.Ω) z (ev x)) → FinRd.GoodRing Fr A → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io) (evT : A →+* T.Fr) (zT : letI := io.toAlgebra; FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ), FinRd.IsIntPt Fr A ev la T io e y evT zT t → ∀ (zV : Spec (CommRingCat.of T.V) ⟶ Or.𝔐.X), FinRd.Roots.ReadsPt Or.𝔐.ξ A T evT zV → Or.𝔐.OmVB → 0 < Dw.p + Dw.q →
    (∀ p' : ℕ, p'.Prime → (p' : ℤ) ∣ discr E → p' ∈ SS) →
    ∀ (EC : Type) [AddCommGroup EC] [Module T.Fr EC] [Module T.V EC] [IsScalarTower T.V T.Fr EC]
      (MC : LieModel Or.𝔐.t.G (gen T zV) EC) (ρC : 𝓞 E →+* Module.End T.Fr EC), MC.IsActOf Or.𝔐.t.act.act ρC →
    ∀ (s : CMType H ⊕ CMType H) (σ : 𝓞 E →+* T.V), (∀ a, GlobalTheory.CompanionTheory.Ar.ValAt Or.𝔐.ξ zV (Or.𝔐.emb s a) (σ a)) →
    ∃ d d' : T.V, (∀ w ∈ lieEig Or MC ρC σ, d • w ∈ Or.𝔐.M.fibAt (Or.𝔐.V s) zV MC) ∧
      (∀ w ∈ Or.𝔐.M.fibAt (Or.𝔐.V s) zV MC, d' • w ∈ lieEig Or MC ρC σ) ∧
      (p : ℝ) ^ (-Small.latExp E SS p) ≤ absT p la T e (algebraMap T.V T.Fr d) ∧
      (p : ℝ) ^ (-Small.latExp E SS p) ≤ absT p la T e (algebraMap T.V T.Fr d') := by sorry
