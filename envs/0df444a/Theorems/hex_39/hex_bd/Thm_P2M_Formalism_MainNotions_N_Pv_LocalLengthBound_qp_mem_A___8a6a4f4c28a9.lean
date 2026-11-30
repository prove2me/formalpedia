-- Prove2me | Theorems.hex_39.hex_bd.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A___8a6a4f4c28a9
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A___8a6a4f4c28a9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:54:12.364434+00:00
-- url     : https://prove2.me/theorems/39bd3735-64ee-51ea-b48f-50791b1fa3de
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound qp mem A   8a6a4f4c28a9: P2 M Formalism Main Notions N Pv Local Length Bound qp mem A   8a6a4f4c28a9
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound qp mem A   8a6a4f4c28a9 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound qp mem A   8a6a4f4c28a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ResiduePi0EqNegPrime.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ResiduePi0EqNegPrime.lean#L92-L94

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
  (hAq : ∀ (i : ZMod n) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    ∃ (o : O) (g' : LetA O n), g' ∈ W.AΔ ∧
      g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g')
  (hqc : ∀ (i : ZMod n) (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A___8a6a4f4c28a9 (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«qp_mem_AΔ'» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A___8a6a4f4c28a9
