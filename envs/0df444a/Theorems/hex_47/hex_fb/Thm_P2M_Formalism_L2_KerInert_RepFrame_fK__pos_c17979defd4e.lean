-- Prove2me | Theorems.hex_47.hex_fb.Thm_P2M_Formalism_L2_KerInert_RepFrame_fK__pos_c17979defd4e
-- name    : P2M_Formalism_L2_KerInert_RepFrame_fK__pos_c17979defd4e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:36.596921+00:00
-- url     : https://prove2.me/theorems/47fbab28-1bc3-5818-b50c-44c9c23a943c
-- title:
--   P2 M Formalism L2 Ker Inert Rep Frame f K  pos c17979defd4e: P2 M Formalism L2 Ker Inert Rep Frame f K  pos c17979defd4e
-- statement:
--   The P2 M Formalism L2 Ker Inert Rep Frame f K  pos c17979defd4e construction uses the P2 M Formalism L2 Ker Inert Rep Frame f K  pos c17979defd4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1067-L1078
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1067-L1078

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_16.hex_6f.Thm_Formalism_L2_G_Pend_dualT
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi dualT)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
  (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (lam : Qbar →+* ℂ_[p])
  (M : ∀ j, X.Lt j → ∀ v : X.Pl, Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
  {j : ℕ} {L0 : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j L0 La') {r : ℕ}
  (b : Fin r → Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) D.host.E)
  (ρ : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v)
  (twK : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), X.G.P.Qq v →+* MaximalUnramifiedExtension p) (wK : WW p →+* MaximalUnramifiedExtension p)
  (hρ : ∀ v s x, lamC lam (embT D (pos ⟨v, s⟩) x) = twE X E v s (ρ v (if IsOddPos s then D.host.conj x else x)))
  (htwK : ∀ v s x, ((twK v s x : MaximalUnramifiedExtension p) : ℂ_[p]) = twE X E v s x)
  (hwK : ∀ w, ((wK w : MaximalUnramifiedExtension p) : ℂ_[p]) = wE p w)

theorem P2M_Formalism_L2_KerInert_RepFrame_fK__pos_c17979defd4e (hconj : ∀ x, D.host.conj (D.host.conj x) = x) (e : X.EA j) (i : Fin r) (s : Fin (X.G.P.n' e.1)) :
    ∑ x : Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1),
        LBc X D b ρ twK e.1 (s, x) i * YX' X M φ twK wK e (s, x) =
      if IsOddPos s then
        twK e.1 s (∑ B, ∑ A, ρ e.1 (b i B A) * Gm X M φ e.1 A (Fin.cast (rank_eq X j).symm e.2.2.1) *
          Gpi X M φ e.1 (Fin.cast (rank_eq X (j + 1)).symm e.2.2.2) B) * wK ((sigW p)^[s.val] ((X.om e.1).omS e.2.1))
      else 0 := by sorry

alias «Formalism».«L2».«KerInert».«RepFrame».«fK'_pos» := P2M_Formalism_L2_KerInert_RepFrame_fK__pos_c17979defd4e
