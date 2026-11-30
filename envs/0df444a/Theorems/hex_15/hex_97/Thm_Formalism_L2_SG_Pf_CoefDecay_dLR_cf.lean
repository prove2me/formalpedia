-- Prove2me | Theorems.hex_15.hex_97.Thm_Formalism_L2_SG_Pf_CoefDecay_dLR_cf
-- name    : Formalism.L2.SG.Pf.CoefDecay.dLR_cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:15:02.802626+00:00
-- url     : https://prove2.me/theorems/1597b3b7-0f32-5bc4-91e2-9504386683cf
-- title:
--   Coef Decay: d LR cf
-- statement:
--   The Coef Decay construction uses the d LR cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CoefDecay.lean#L139-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CoefDecay.lean#L139-L156

import Definitions.hex_2c.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecayA
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CoefDecay
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable {σ : B.Mat k r → (H →L[ℂ] H)}

theorem Formalism.L2.SG.Pf.CoefDecay.dLR_cf (hσ : Formalism.MainNotions.S.IsURepOn (B.GV k r) σ) {v v' : H}
    (hv : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v) (hv' : Formalism.MainNotions.S.IsSmoothVec (k := k) (r := r) σ v')
    (T : Wq →L[ℂ] Wp) :
    ∀ u w : List (B.Mat k r), (∀ X ∈ u, Formalism.MainNotions.S.InLieHpk k r X) → (∀ X ∈ w, Formalism.MainNotions.S.InLieHpk k r X) →
      ∀ g ∈ B.GV k r, B.dLR u w (cf σ v v' T) g = cf σ (Formalism.MainNotions.S.dsigW σ u v) (Formalism.MainNotions.S.dsigW σ w v') T g
  := by sorry
