-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.MaxPrin.far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:35.92624+00:00
-- url     : https://prove2.me/submissions/43366e2a-342e-4848-9bc1-9c158d7a1d31

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_3c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctions
import Theorems.hex_fb.hex_fd.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_smul_mem_latZ
import Theorems.hex_e8.hex_e7.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_scale
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_exists_shell
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_3c.hex_2b.Thm_GlobalTheory_CompanionTheory_BZCore_latZ_anti
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore GlobalTheory.CompanionTheory.BZCore.MaxPrin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {d : ℕ}
namespace GlobalTheory.CompanionTheory.BZCore.MaxPrin
theorem _root_.solution (z : GL (Fin d) k) (ϖ : k)
    (hz : (z : Matrix (Fin d) (Fin d) k) = ϖ • (1 : Matrix (Fin d) (Fin d) k))
    (hϖ : ValuativeRel.valuation k ϖ < 1) (hϖ0 : ϖ ≠ 0) (F : COSub k d → (Fin d → k) → ℂ) (c : ℂ)
    (hS : ∀ (L : COSub k d) (x : Fin d → k), F (L.act z) ((z : Matrix (Fin d) (Fin d) k).mulVec x) = F L x)
    (r₁ : ℕ)
    (hr₁ : ∀ y : Fin d → k, y ∈ (latZ z 0).sub → y ∉ (latZ z 1).sub → ∀ r : ℕ, r₁ ≤ r →
      F (latZ z (r : ℤ)) y = c)
    (w : Fin d → k) (hw : w ∉ (latZ z (-(r₁ : ℤ))).sub) : F (latZ z 0) w = c := by
  have hw0 : w ≠ 0 := fun h => hw (h ▸ (latZ z (-(r₁ : ℤ))).sub.zero_mem)
  obtain ⟨m, hm, hm1⟩ := exists_shell z ϖ hz hϖ hϖ0 w hw0
  have hlt : m < -(r₁ : ℤ) := by
    by_contra hge
    exact hw (latZ_anti z ϖ hz hϖ hϖ0 _ _ (not_lt.1 hge) hm)
  have h0 : ϖ ^ (-m) • w ∈ (latZ z 0).sub := by
    have := (smul_mem_latZ z ϖ hz hϖ0 (-m) m w).2 hm
    rwa [neg_add_cancel] at this
  have h1 : ϖ ^ (-m) • w ∉ (latZ z 1).sub := by
    intro h
    have e : (1 : ℤ) = -m + (m + 1) := by ring
    rw [e] at h
    exact hm1 ((smul_mem_latZ z ϖ hz hϖ0 (-m) (m + 1) w).1 h)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -m := ⟨(-m).toNat, by omega⟩
  have h2 := hr₁ _ h0 h1 t (by omega)
  rw [ht, scale z ϖ hz hϖ0 F hS] at h2
  exact h2
end GlobalTheory.CompanionTheory.BZCore.MaxPrin
