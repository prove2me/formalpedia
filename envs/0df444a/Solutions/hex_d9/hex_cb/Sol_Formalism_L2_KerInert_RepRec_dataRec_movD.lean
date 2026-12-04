-- Prove2me | solution 1 for Formalism.L2.KerInert.RepRec.dataRec_movD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:32.510016+00:00
-- url     : https://prove2.me/submissions/151554d4-6613-49cd-b40a-96867321c3fb

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Theorems.hex_e7.hex_6d.Thm_Formalism_L2_KerInert_RepComb_intOff_movD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
namespace Formalism.L2.KerInert.RepRec
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (D : D7) (cl : ℕ)
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) (G : ∀ j, X.Lt j → X.Lt (j + 1) → (Formalism.L2.Col.Sp D.host.E ((X.Pj j).m + 1) ≃ₗ[D.host.E] Formalism.L2.Col.Sp D.host.E ((X.Pj j).m + 1))) (G' : ∀ j, X.Lt j → X.Lt (j + 1) → (Formalism.L2.Col.Sp D.host.E ((X.Pj (j + 1)).m + 1) ≃ₗ[D.host.E] Formalism.L2.Col.Sp D.host.E ((X.Pj (j + 1)).m + 1))) (h : DataRec X D cl Ξ) :
    DataRec X D cl (fun j La La' => Formalism.L2.PairingIndexBounds.F.movD (Ξ j La La') (G j La La') (G' j La La')) := by
  obtain ⟨S, hS, hpS, hΞ⟩ := h
  exact ⟨S, hS, hpS, fun j La La' x => Formalism.L2.KerInert.RepComb.intOff_movD _ _ _ (hΞ j La La') x⟩
end Formalism.L2.KerInert.RepRec
