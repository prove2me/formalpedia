-- Prove2me | solution 1 for GlobalTheory.NTr.zt_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:43.336891+00:00
-- url     : https://prove2.me/submissions/d3f294b3-fc84-47ed-93fe-bdf5bbc84a16

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Theorems.hex_fb.hex_5e.Thm_GlobalTheory_Glue_KTExp_map_eOm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.NTr
namespace GlobalTheory.NTr
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (p n : ℕ) (hp : 0 < p) :
    IsPrimitiveRoot (zt ε p n) (p ^ n) := by
  have h := GlobalTheory.Glue.KTExp.map_eOm ε (1 / (p : ℚ) ^ n)
  have hn : p ^ n ≠ 0 := pow_ne_zero _ hp.ne'
  have hc := Complex.isPrimitiveRoot_exp (p ^ n) hn
  have e : Complex.exp (2 * Real.pi * Complex.I * (((1 / (p : ℚ) ^ n : ℚ)) : ℂ)) = Complex.exp (2 * Real.pi * Complex.I / ((p ^ n : ℕ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [e] at h
  unfold zt
  rw [← h] at hc
  exact (IsPrimitiveRoot.map_iff_of_injective ε.injective).mp hc
end GlobalTheory.NTr
