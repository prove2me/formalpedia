-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.stepLevel_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:30:59.409234+00:00
-- url     : https://prove2.me/submissions/533963a6-6f23-480b-bcaa-e40383f3eab5

import Definitions.hex_7e.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrCore
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Theorems.hex_91.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_cong
import Theorems.hex_3b.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_natCast_smul_mem
import Theorems.hex_f8.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_smul_lv_of
import Theorems.hex_31.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_loc_stab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
open Formalism.L2.Herm
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
theorem _root_.solution {hc : CMData F E} {S : HSpace E} {gp : Fin 2 → ℕ} {T f : ℕ}
    (lev : StepLevel hc S gp T f) (k : GL (Fin S.rank) 𝒜) (hkU : k ∈ UAf hc S)
    (hst : ∀ u, u ∈ hat F lev.Lb ↔ (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u ∈ hat F lev.Lb)
    (hcg : ∀ u ∈ hat F (dualL hc S lev.Lb), ∃ z ∈ hat F (dualL hc S lev.Lb),
      (k : Matrix (Fin S.rank) (Fin S.rank) 𝒜) *ᵥ u - u = ((T * gp 0 * gp 1 : ℕ) : 𝒜) • z) :
    k ∈ lev.U := by
  rw [lev.U_eq]
  refine ⟨hkU, fun v => ?_⟩
  have hlev : bc (prV (E := E) v) k ∈ levelVL hc.sig S.gram v lev.Lb :=
    Subgroup.mem_inf.2 ⟨afsplit_bc_mem hc.sig S.gram v k hkU, fun x => loc_stab v k hst x⟩
  have hTd : ∀ x ∈ dualL hc S lev.Lb, (T : E) • x ∈ lev.Lb := lev.Lb_dual
  have hTz : ∀ z ∈ lv v (dualL hc S lev.Lb), (T : E ⊗[F] v.adicCompletion F) • z ∈ lv v lev.Lb := by
    intro z hz
    have := smul_lv_of v (T : E) hTd hz
    rwa [map_natCast] at this
  have hmono : lv v lev.Lb ≤ lv v (dualL hc S lev.Lb) := Submodule.span_mono (Set.image_mono lev.Lb_int)
  by_cases hTv : (T : 𝓞 F) ∈ v.asIdeal
  · rw [lev.UlocAlt v hTv]
    refine ⟨hlev, fun y hy => ?_⟩
    obtain ⟨z, hz, hze⟩ := loc_cong v k _ hcg y hy
    rw [hze, show ((T * gp 0 * gp 1 : ℕ) : E ⊗[F] v.adicCompletion F) = ((gp 0 * gp 1 : ℕ) : E ⊗[F] v.adicCompletion F) *
      (T : E ⊗[F] v.adicCompletion F) by push_cast; ring, mul_smul]
    exact natCast_smul_mem v _ (hTz z hz)
  by_cases hg0 : (gp 0 : 𝓞 F) ∈ v.asIdeal
  · refine lev.Uloc_g 0 v hg0 _ ⟨hlev, fun y hy => ?_⟩
    obtain ⟨z, hz, hze⟩ := loc_cong v k _ hcg y (hmono hy)
    refine ⟨((gp 1 : ℕ) : E ⊗[F] v.adicCompletion F) • ((T : E ⊗[F] v.adicCompletion F) • z),
      natCast_smul_mem v _ (hTz z hz), ?_⟩
    rw [hze, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  by_cases hg1 : (gp 1 : 𝓞 F) ∈ v.asIdeal
  · refine lev.Uloc_g 1 v hg1 _ ⟨hlev, fun y hy => ?_⟩
    obtain ⟨z, hz, hze⟩ := loc_cong v k _ hcg y (hmono hy)
    refine ⟨((gp 0 : ℕ) : E ⊗[F] v.adicCompletion F) • ((T : E ⊗[F] v.adicCompletion F) • z),
      natCast_smul_mem v _ (hTz z hz), ?_⟩
    rw [hze, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  rw [lev.Uloc_hyp v hg0 hg1 hTv]
  exact hlev
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
