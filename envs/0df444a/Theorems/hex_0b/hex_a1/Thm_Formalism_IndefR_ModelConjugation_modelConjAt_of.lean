-- Prove2me | Theorems.hex_0b.hex_a1.Thm_Formalism_IndefR_ModelConjugation_modelConjAt_of
-- name    : Formalism.IndefR.ModelConjugation.modelConjAt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:45.593277+00:00
-- url     : https://prove2.me/theorems/0ba1b722-eeb9-50e5-8a1d-0c30c8aa668a
-- title:
--   Model Conjugation: model Conj At of
-- statement:
--   The Model Conjugation construction uses the model Conj At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L184-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L184-L242

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.ModelConjugation.modelConjAt_of (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : Formalism.IndefR.Mult.DSModel V S)
    (v : NumberField.InfinitePlace X.B.I.F) (τ : D.what₂.Tau) (hN : V.rank = X.B.I.n)
    (hlamX : Formalism.QuantumDeterminants.IsHCParam (X.B.lam v)) (hX : ℝ) (hgapX : Formalism.QuantumDeterminants.GapAtLeast (X.B.I.ε v) (X.B.lam v) hX)
    (hbigX : 2 * (X.B.I.n : ℝ) < hX)
    (hlamM : Formalism.QuantumDeterminants.IsHCParam (M.lam τ)) (hM : ℝ) (hgapM : Formalism.QuantumDeterminants.GapAtLeast (M.ε τ) (M.lam τ) hM)
    (hbigM : 2 * (V.rank : ℝ) < hM)
    (hε : ∀ a, M.ε τ a = X.B.I.ε v (Fin.rev (finCongr hN a)))
    (hl : ∀ a, M.lam τ a = -X.B.lam v (Fin.rev (finCongr hN a)))
    (A : Matrix (Fin V.rank) (Fin X.B.I.n) ℂ) (A' : Matrix (Fin X.B.I.n) (Fin V.rank) ℂ) (h1 : A * A' = 1)
    (h2 : A' * A = 1) (hJ : Aᴴ * PI.UpqRep.Jm (M.ε τ) * A = PI.UpqRep.Jm (X.B.I.ε v)) :
    ModelConjAt X M v τ A A' := by sorry
