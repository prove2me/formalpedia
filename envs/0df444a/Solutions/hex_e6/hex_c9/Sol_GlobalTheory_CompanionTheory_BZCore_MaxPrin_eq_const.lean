-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.MaxPrin.eq_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:34.128406+00:00
-- url     : https://prove2.me/submissions/241f75a7-32f0-4451-a3ae-e3c7cecb0d24

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_3c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctions
import Theorems.hex_7a.hex_5e.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_scale_inv
import Theorems.hex_52.hex_06.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_shell_unif
import Theorems.hex_d7.hex_a4.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_far
import Theorems.hex_4b.hex_cc.Thm_GlobalTheory_CompanionTheory_BZCore_MaxPrin_eq_const_standard_lattice_refining
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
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
theorem _root_.solution (hd : 0 < d) (z : GL (Fin d) k) (ϖ : k)
    (hz : (z : Matrix (Fin d) (Fin d) k) = ϖ • (1 : Matrix (Fin d) (Fin d) k))
    (hϖ : ValuativeRel.valuation k ϖ < 1) (hϖ0 : ϖ ≠ 0) (F : COSub k d → (Fin d → k) → ℂ) (c : ℂ)
    (hR : Refines F) (hP : ∀ (L : COSub k d) (x l : Fin d → k), l ∈ L.sub → F L (x + l) = F L x)
    (hS : ∀ (L : COSub k d) (x : Fin d → k), F (L.act z) ((z : Matrix (Fin d) (Fin d) k).mulVec x) = F L x)
    (hN : ∀ x : Fin d → k, x ≠ 0 → ∃ s : ℕ, ∀ y : Fin d → k, y - x ∈ (latZ z (s : ℤ)).sub → ∀ r : ℕ, s ≤ r →
      F (latZ z (r : ℤ)) y = c) (r : ℕ) (x : Fin d → k) : F (latZ z (r : ℤ)) x = c := by
  obtain ⟨r₁, hr₁⟩ := shell_unif z F c hN
  rw [scale_inv z ϖ hz hϖ0 F hS]
  exact eq_const_standard_lattice_refining hd z ϖ hz hϖ hϖ0 F c hR hP hS r₁ (far z ϖ hz hϖ hϖ0 F c hS r₁ hr₁) _
end GlobalTheory.CompanionTheory.BZCore.MaxPrin
