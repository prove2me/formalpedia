-- Prove2me | Theorems.hex_1c.hex_7e.Thm_GlobalTheory_T_local_theta_nonsplit_invariant
-- name    : GlobalTheory.T.local_theta_nonsplit_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:28:08.478142+00:00
-- url     : https://prove2.me/theorems/1c7ee4c1-0de3-5410-9c20-419da41527c0
-- title:
--   T: local theta nonsplit invariant
-- statement:
--   The T construction uses the local theta nonsplit invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaNonsplitInvariantStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalThetaNonsplitInvariantStatement.lean#L11-L16

import Mathlib
import Definitions.hex_0e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_92.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaNonsplitInvariantStatement
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_theta_nonsplit_invariant : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
    ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), (∀ k ∈ KAt σ G.W v, ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v),
      Acts (evFin F v) (om (1, k)) φ φ₁ → Rf.p v φ₁ = Rf.p v φ) → ∃ c : ℂ, Rf.p v φ = c • Rf.p v (G.M.vac v) := by sorry
