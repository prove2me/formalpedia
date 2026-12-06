-- Prove2me | Theorems.hex_0a.hex_1e.Thm_GlobalTheory_SeeResAt_core
-- name    : GlobalTheory.SeeResAt.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:36:47.370216+00:00
-- url     : https://prove2.me/theorems/0a1ea7e0-9156-58a1-a616-e96ee903e712
-- title:
--   See Res At: core
-- statement:
--   The See Res At construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L225-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueLevelCharacterArgumentAtTypePlace.lean#L225-L345

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_5b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesOverNormAndCoverWithConjugates
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueLevelCharacterArgumentAtTypePlace
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeResAt
open Classical Matrix GlobalTheory.SeeConjChar
open Formalism.L2.SG.HidaSetting PI.UnitaryDimensionFormula.unitaryCongruence
open scoped TensorProduct

theorem GlobalTheory.SeeResAt.core (I : AutInst) {κ : Type} [CommRing κ] (π : IntAf I.F I.E →+* κ) {g : ℕ} (hg : (g : κ) = 0)
    {ρ k r : ℕ} (hn : I.n = r) (hle : r ≤ I.n) (hr : ρ + k < r)
    (e f : Fin ρ → VA I) (z : VA I) (b bd : Fin k → VA I) (ew : I.E ⊗[I.F] Af I.F)
    (hint : (∀ a, e a ∈ I.Lf ∧ f a ∈ I.Lf) ∧ z ∈ I.Lf ∧ ∀ i, b i ∈ I.Lf ∧ bd i ∈ I.Lf)
    (hgram : ∀ a c, ZMod' I g (hA I (e a) (e c)) ∧ ZMod' I g (hA I (f a) (f c)) ∧
      ZMod' I g (hA I (e a) (f c) - if a = c then 1 else 0))
    (hz : ∀ a, ZMod' I g (hA I (e a) z) ∧ ZMod' I g (hA I (f a) z))
    (hW : ∀ i, ZMod' I g (hA I z (b i)) ∧ ZMod' I g (hA I z (bd i)) ∧
      ∀ a, ZMod' I g (hA I (e a) (b i)) ∧ ZMod' I g (hA I (f a) (b i)) ∧
        ZMod' I g (hA I (e a) (bd i)) ∧ ZMod' I g (hA I (f a) (bd i)))
    (hew : ew ∈ IntAf I.F I.E) (hbd : ∀ i, bd i = sigA I ew • bd i)
    (hdual : ∀ i j, ZMod' I g (hA I (bd i) (b j) - if i = j then ew else 0))
    (s : Bool) (hs1 : s = true → π ⟨ew, hew⟩ = 1) (hs0 : s = false → π ⟨ew, hew⟩ = 0)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) (hβ : ∀ x, x ∈ I.Lf ↔ ∀ i, ((β⁻¹).val *ᵥ x) i ∈ IntAf I.F I.E)
    (w : Fin I.n → VA I)
    (hw1 : s = true → w = flagV ρ k I.n e f b z) (hw0 : s = false → w = flagV ρ k I.n e f (fun i => bd (Fin.rev i)) z)
    (hred : ∀ i j, ∃ hm : ((β⁻¹).val *ᵥ w j) i ∈ IntAf I.F I.E, π ⟨_, hm⟩ = if i = j then 1 else 0)
    (y : GL (Fin I.n) (IntAf I.F I.E)) (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F))
    (hM : M = β.val * y.val.map (IntAf I.F I.E).subtype * (β⁻¹).val) :
    resOf π ((∑ a, hA I (f a) (M *ᵥ nxt e z a)) +
      ∑ i : Fin k, if hi : i.1 + 1 < k then hA I (bd i) (M *ᵥ b ⟨i.1 + 1, hi⟩) else 0) =
    ∑ i : Fin r, ∑ j : Fin r, if symEdge ρ k i j then ((wA ρ k s i j : ℤ) : κ) *
      (upperLeftBlock hle (Formalism.UG.bc π y)).val i j else 0 := by sorry
