-- Prove2me | Theorems.hex_48.hex_67.Thm_GlobalTheory_RayEv_Transport_Loc_germ
-- name    : GlobalTheory.RayEv.Transport.Loc.germ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T17:10:08.20876+00:00
-- url     : https://prove2.me/theorems/4867db32-ea49-56e7-bf53-f8bfce336df2
-- title:
--   Loc: germ
-- statement:
--   The Loc construction uses the germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValidGaugeImpliesValid.lean#L141-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValidGaugeImpliesValid.lean#L141-L192

import Mathlib
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_c3.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PreUniformization
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_12.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPointStatement
import Definitions.hex_d9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeriesStatement
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv GlobalTheory.RayEv.Transport
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal R) D A G)
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] {oa : D.toPre.OAct O} (Y : Ray oa)
variable {U Y}
variable [IsNoetherianRing R] [hc : IsAdicComplete (maximalIdeal R) R]

theorem GlobalTheory.RayEv.Transport.Loc.germ {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C)
    (hf : ∀ r, ‖f r‖ ≤ 1) (hf' : ∀ r ∈ maximalIdeal R, ‖f r‖ < 1) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {m : ℕ}
    {x : overAt (spMap f) (Jet C ρ m) ⟶ Y.H} {x' : overAt (spMap f) (Jet C ρ m) ⟶ G} {e' : Frame U.LG.L x'.left}
    {e : Frame D.toPre.P.L (x ≫ Y.q).left} (h : Loc U Y x x' e' e) {k : ℕ} {σ : H0 U.LG.L k}
    {F : ∀ α, D.toPre.SecB k α} (hF : ∀ l, U.ExpandsAt l k σ F) {g : D.toPre.X → MvPowerSeries ρ C}
    (hg : ∀ α y J, Good D.toPre.P.L y J → sval (F α) (x ≫ Y.q).left y J * (val ((Y.Φ _ x).s α) (𝟙 _) y J).val =
      gs (𝟙 _) y ⊤ (toΓ _ (psJet m (g α))) * (val e (𝟙 _) y J ^ k).val) :
    (∀ n : ρ →₀ ℕ, (n.sum fun _ k => k) ≤ m → Summable fun α => MvPowerSeries.coeff n (g α)) ∧
      ∀ g₀ : MvPowerSeries ρ C, (∀ n : ρ →₀ ℕ, HasSum (fun α => MvPowerSeries.coeff n (g α)) (MvPowerSeries.coeff n g₀)) →
        ∀ y J, Good U.LG.L y J →
          sval σ x'.left y J = gs (𝟙 _) y ⊤ (toΓ _ (psJet m g₀)) * (val e' (𝟙 _) y J ^ k).val := by sorry
