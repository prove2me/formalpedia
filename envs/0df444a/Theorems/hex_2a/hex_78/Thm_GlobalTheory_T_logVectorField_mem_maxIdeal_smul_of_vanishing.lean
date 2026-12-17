-- Prove2me | Theorems.hex_2a.hex_78.Thm_GlobalTheory_T_logVectorField_mem_maxIdeal_smul_of_vanishing
-- name    : GlobalTheory.T.logVectorField_mem_maxIdeal_smul_of_vanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:27:26.802345+00:00
-- url     : https://prove2.me/theorems/2a7866cc-4e89-5ce4-9212-354a9ae66830
-- title:
--   T: log Vector Field mem max Ideal smul of vanishing
-- statement:
--   The T construction uses the log Vector Field mem max Ideal smul of vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishingStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishingStatement.lean#L20-L21

import Mathlib
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishing
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_60.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishingStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
open GlobalTheory.LocM GlobalTheory.PolFan ReciprocityTheory.AnForm.R
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartDer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.logVectorField_mem_maxIdeal_smul_of_vanishing : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)), SmoothOfRelativeDimension Dw.dim (genStr Y) → FinalTheorems.Snc (genBdIdeal Y) → ∀ (U : Y.X.affineOpens) (D : logDer Y.s (Scheme.IdealSheafData.vanishingIdeal (interior Y).compl) U) (m : Ideal Γ(Y.X, U.1)), m.IsMaximal → ∀ x : Y.X, x ∉ interior Y → x ∈ U.1 → (∀ f ∈ m, x ∉ Y.X.basicOpen f) → ∀ (k : Type) [Field k] (m' d : ℕ) (ξ : Sp (ChartRing k m' d) ⟶ gen Y) (x' : gen Y), ξ (closedPoint _) = x' → genι Y x' = x → IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom → (FinalTheorems.stalkId (genBdIdeal Y) (ξ (closedPoint _))).map (Scheme.stalkClosedPointTo ξ).hom = Ideal.span {∏ i, bdParam k m' d i} → (∀ p : Sp (ChartRing k m' d), ξ p ∈ genBd Y ↔ ∏ i, bdParam k m' d i ∈ p.asIdeal) → ∀ (hU : ⊤ ≤ (ξ ≫ genι Y) ⁻¹ᵁ U.1) (DR : Derivation ℤ (ChartRing k m' d) (ChartRing k m' d)) (a : Fin m' → (ChartRing k m' d)), (∀ r, DR (valR (ξ ≫ genι Y) U.1 r) = valR (ξ ≫ genι Y) U.1 (D.1 r)) → (∀ i, DR (bdParam k m' d i) = a i * bdParam k m' d i) → (∀ r, residue _ (DR r) = 0) → (∀ i, residue _ (a i) = 0) → D ∈ m • (⊤ : Submodule Γ(Y.X, U.1) (logDer Y.s (Scheme.IdealSheafData.vanishingIdeal (interior Y).compl) U)) := by sorry
