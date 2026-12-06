-- Prove2me | Theorems.hex_20.hex_7b.Thm_GlobalTheory_GridJoin_exists_weil_ordered
-- name    : GlobalTheory.GridJoin.exists_weil_ordered
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:51:07.465779+00:00
-- url     : https://prove2.me/theorems/207bc7ab-f6c5-5722-a2c6-a157018b1133
-- title:
--   Grid Join: exists weil ordered
-- statement:
--   The Grid Join construction uses the exists weil ordered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPermOfCardFalse.lean#L168-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPermOfCardFalse.lean#L168-L280

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Definitions.hex_16.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormulaStatement
import Definitions.hex_be.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCountStatement
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardWeightSetGridEqGridRowSpaceRankStatement
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.SignedHC
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin

theorem GlobalTheory.GridJoin.exists_weil_ordered : ∀ {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts},
    HostHyp D → sc.cGap = 1 → ∀ {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil), W.Over R →
    ∃ W' : G'.Weil, W'.Over R ∧ W'.ψ = W.ψ ∧ W'.θ = W.θ ∧ W'.cart = W.cart ∧ W'.om = W.om ∧ W'.vac = W.vac ∧
      W'.cosVec = W.cosVec ∧ (∀ j, W'.onb (.grid 0 j) = W.onb (.grid 0 j)) ∧
      (∀ X : GlobalTheory.ChiGrid.Node, X.InRange D.R.m → (∀ j, X ≠ .grid 0 j) → X ≠ .top 0 → ∀ τ,
        ∃ σ : Equiv.Perm (Fin (G'.V X).rank), W'.onb X τ = (W.onb X τ).submatrix id σ) ∧
      (∀ τ, ∃ σ : Equiv.Perm (Fin (G'.V (.core D.R.m)).rank),
        W'.onb (.top 0) τ = (W.onb (.core D.R.m) τ).submatrix id σ) ∧
      (∀ i j, 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.grid i j)).rank → ℝ)
        (ε : Fin (G'.V (.grid i j)).rank → Bool), IsEnum (GlobalTheory.Grid.parV D i j τ) lam ε ∧
        (W'.onb (.grid i j) τ)ᴴ * gramAt D (G'.V (.grid i j)) τ * W'.onb (.grid i j) τ = Formalism.REAL.Jm ε) ∧
      (∀ i, i ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.core i)).rank → ℝ) (ε : Fin (G'.V (.core i)).rank → Bool),
        IsEnum (GlobalTheory.Grid.parP D i τ) lam ε ∧
        (W'.onb (.core i) τ)ᴴ * gramAt D (G'.V (.core i)) τ * W'.onb (.core i) τ = Formalism.REAL.Jm ε) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, ∃ (lam : Fin (G'.V (.top j)).rank → ℝ) (ε : Fin (G'.V (.top j)).rank → Bool),
        IsEnum (GlobalTheory.Grid.parXp D j τ) lam ε ∧
        (W'.onb (.top j) τ)ᴴ * gramAt D (G'.V (.top j)) τ * W'.onb (.top j) τ = Formalism.REAL.Jm ε) ∧
      W'.cart (.top 0) = W'.cart (.core D.R.m) ∧ W'.onb (.top 0) = W'.onb (.core D.R.m) := by sorry
