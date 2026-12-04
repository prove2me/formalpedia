-- Prove2me | Theorems.hex_03.hex_c0.Thm_Formalism_L2_KerInert_RepFrame_frVec_inr_same
-- name    : Formalism.L2.KerInert.RepFrame.frVec_inr_same
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:49.35382+00:00
-- url     : https://prove2.me/theorems/03c01662-9438-5fae-a066-a7e0153a86b6
-- title:
--   Rep Frame: fr Vec inr same
-- statement:
--   The Rep Frame construction uses the fr Vec inr same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L516-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L516-L540

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
  {T : Type} [Fintype T] (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
  (M : ∀ j, X.Lt j → ∀ v : X.Pl, Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))

theorem Formalism.L2.KerInert.RepFrame.frVec_inr_same {j : ℕ} {L0 : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j L0 La') (e : X.EA j)
    (s : Fin (X.G.P.n' e.1)) (B : Fin ((X.Pj (j + 1)).m + 1)) (A : Fin ((X.Pj j).m + 1)) :
    letI := wittFractionAlgebraCp p
    letI := Formalism.L2.G.Pend.algKfC E.toCEmb
    frVec X E pos M φ (Sum.inr e) (pos ⟨e.1, s⟩, B, A) =
      if IsOddPos s then
        mAt X ℂ_[p] j e.1 s (M j L0 e.1 * (φ.g e.1 : Matrix _ _ _)) (Fin.cast (rank_eq X j) A) e.2.2.1 *
          mAt X ℂ_[p] (j + 1) e.1 s ((((φ.g' e.1)⁻¹ : GL _ _) : Matrix _ _ _) * (M (j + 1) La' e.1)⁻¹) e.2.2.2
            (Fin.cast (rank_eq X (j + 1)) B) *
          algebraMap (K0 p) ℂ_[p] (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] ((X.om e.1).omS e.2.1)))
      else 0 := by sorry
