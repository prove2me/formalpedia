-- Prove2me | Theorems.hex_00.hex_00.Thm_Formalism_L2_KerInert_RepLt_combAtLt_scalar
-- name    : Formalism.L2.KerInert.RepLt.combAtLt_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:52:09.500914+00:00
-- url     : https://prove2.me/theorems/0000d495-a05d-5789-9035-899e7036ba0c
-- title:
--   Rep Lt: comb At Lt scalar
-- statement:
--   The Rep Lt construction uses the comb At Lt scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K1RepresentativesLTOfDictionary.lean#L217-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/K1RepresentativesLTOfDictionary.lean#L217-L230

import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_10.hex_01.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTwLat
import Definitions.hex_4a.hex_ae.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAsm
import Definitions.hex_ca.hex_82.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepScal
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_52.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K1RepresentativesLTOfDictionary
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepLt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.KerInert.RepComb

theorem Formalism.L2.KerInert.RepLt.combAtLt_scalar {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
    (T : TaylorLogMetric.Tor D) (e : TaylorLogMetric.FamE D) (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
    (G : ∀ j, X.Lt j → X.Lt (j + 1) → TaylorLogMetric.VC D ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ)
    (s : ∀ j, X.Lt j → X.Lt (j + 1) → ℂ) (k : ∀ j, X.Lt j → X.Lt (j + 1) → ℤ)
    (h : CombAtLt X hfin D large₂ Lg' (fun j La La' => TaylorLogMetric.pSer D lam (G j La La')) T e lam)
    (hs : ∀ j, j < X.mm → ∀ (L0 : X.Lt j), L0 ∈ Formalism.L2.G.Pend.repOf X.Lv hfin j → ∀ La' : X.Lt (j + 1),
      (X.Pj (j + 1)).IsLatTup La'.2 → s j L0 La' ∈ TaylorLogMetric.Qbar ∧ ‖(p : ℂ_[p]) ^ k j L0 La' * TaylorLogMetric.lamC lam (s j L0 La')‖ ≤ 1) :
    CombAtLt X hfin D large₂ Lg'
      (fun j La La' => ((p : ℂ_[p]) ^ k j La La') • TaylorLogMetric.pSer D lam (fun z => s j La La' * G j La La' z)) T e lam := by sorry
