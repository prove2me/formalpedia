-- Prove2me | solution 1 for Formalism.L2.Col.IsInertNbr.smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:05:57.816578+00:00
-- url     : https://prove2.me/submissions/a8d7227c-8e9f-4994-8f47-8bf811ac1e9f

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Theorems.hex_6f.hex_e1.Thm_Formalism_L2_Col_inType_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
namespace IsInertNbr
theorem _root_.solution {P : Ideal (𝓞 E)} {s : List ℕ} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : IsInertNbr P s N N') : (P ^ s.sum) • N ≤ N' ∧ (P ^ s.sum) • N' ≤ N := by
  obtain ⟨⟨e1⟩, ⟨e2⟩⟩ := h
  constructor
  · rw [Submodule.smul_le]
    intro r hr x hx
    have h0 : e1 (Submodule.Quotient.mk (r • (⟨x, hx⟩ : N))) = 0 := by
      rw [Submodule.Quotient.mk_smul, map_smul]
      exact inType_smul_eq_zero hr _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h0
    exact (Submodule.mem_inf.1 (Submodule.mem_comap.1 h0)).1
  · rw [Submodule.smul_le]
    intro r hr x hx
    have h0 : e2 (Submodule.Quotient.mk (r • (⟨x, hx⟩ : N'))) = 0 := by
      rw [Submodule.Quotient.mk_smul, map_smul]
      exact inType_smul_eq_zero hr _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at h0
    exact (Submodule.mem_inf.1 (Submodule.mem_comap.1 h0)).1
end IsInertNbr
end Formalism.L2.Col
