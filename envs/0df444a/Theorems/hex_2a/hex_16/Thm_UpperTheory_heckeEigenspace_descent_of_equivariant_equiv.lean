-- Prove2me | Theorems.hex_2a.hex_16.Thm_UpperTheory_heckeEigenspace_descent_of_equivariant_equiv
-- name    : UpperTheory.heckeEigenspace_descent_of_equivariant_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:11:51.61864+00:00
-- url     : https://prove2.me/theorems/2a160890-e5ef-5b54-be7b-87be52b9abe4
-- title:
--   Upper Theory: hecke Eigenspace descent of equivariant equiv
-- statement:
--   The Upper Theory construction uses the hecke Eigenspace descent of equivariant equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitTensorPairings/HeckeEigenspaceDescentOfEquivariantEquiv.lean#L134-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitTensorPairings/HeckeEigenspaceDescentOfEquivariantEquiv.lean#L134-L187

import Mathlib
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemilinearDescentToBaseChangeOfFormStatement
import Definitions.hex_2c.hex_03.Def_Development_AutomorphicArithmetic_UnitTensorPairings_HeckeEigenspaceDescentOfEquivariantEquiv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_TwInputs_Move_RealMove_Sb
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.TwInputs.Move GlobalTheory.HeightCounting.SideCopy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.heckeEigenspace_descent_of_equivariant_equiv :
    ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S), D.nexp.U = Formalism.IndefR.NX.U D.nd → PsiLaw D S In.θ → (∀ i, In.Sb ⊆ D.ntw.S0 i) → ∀ (c : ∀ (i : D.ntw.Tw) (_b : Bool) (_P : PlE D.host), (D.ntw.O i)ˣ) (eF : ∀ i j b, 1 ≤ j → j ≤ D.R.m → D.nexp.Fm i j b ≃ₗ[FractionRing (D.ntw.O i)] Fm S i j b), (∀ i j b (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (g : G0g D.nd) (y : D.nexp.Fm i j b), eF i j b h1 h2 (D.nexp.actG i j b g y) = actG S i j b (In.rho j h1 h2) (In.chi j h1 h2) g (eF i j b h1 h2 y)) → (∀ i j b (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (k : ℕ) (P : PlE D.host) (y : D.nexp.Fm i j b), P ∉ D.ntw.S0 i → IsSplitPl D.host P → k ≤ D.R.r → eF i j b h1 h2 (D.nexp.hkF i j b k P y) = algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (c i b P) ^ k • hkF D S i j b (In.hL j) (In.hs j h1 h2) k P (eF i j b h1 h2 y)) → ∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool), 1 ≤ j → j ≤ D.R.m → ∀ ev : ℕ → PlE D.host → FractionRing (D.ntw.O i), GlobalTheory.EigTie.IsEigSys D.nexp i j b ev → ∃ σ : D.what₂.FT, D.what₂.isot j σ ≠ ⊥ ∧ D.nd.goodRow σ ∧ ∀ k P, 1 ≤ k → k ≤ D.R.r → IsSplitPl D.host P → P ∉ D.ntw.S0 i → ev k P = algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (c i b P) ^ k * (show FractionRing (D.ntw.O i) from readLL0 S i b (In.eig j σ k P)) := by sorry
