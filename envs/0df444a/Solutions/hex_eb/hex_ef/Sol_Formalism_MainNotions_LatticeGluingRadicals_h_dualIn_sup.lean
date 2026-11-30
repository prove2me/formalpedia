-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_dualIn_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:11:47.916354+00:00
-- url     : https://prove2.me/submissions/773df641-aa0a-43bd-8d02-f3bebb71d031

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_19.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_mem_dualIn
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_ec.hex_52.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {U₁ U₂ : Submodule E S.V} (ho : ∀ x ∈ U₁, ∀ y ∈ U₂, S.hT x y = 0)
    {M N : Submodule (𝓞 E) S.V} (hM : spanE S M = U₁) (hN : spanE S N = U₂) :
    dualIn S (M ⊔ N) = dualIn S M ⊔ dualIn S N := by
  have hMU : M ≤ toO S U₁ := hM ▸ g_le_span M
  have hNU : N ≤ toO S U₂ := hN ▸ g_le_span N
  apply le_antisymm
  · intro x hx
    obtain ⟨h1, h2⟩ := g_mem_dualIn.1 hx
    rw [h_span_sup, hM, hN] at h2
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h2
    refine Submodule.add_mem_sup (g_mem_dualIn.2 ⟨fun y hy => ?_, hM ▸ ha⟩)
      (g_mem_dualIn.2 ⟨fun y hy => ?_, hN ▸ hb⟩)
    · obtain ⟨o, ho'⟩ := h1 y (Submodule.mem_sup_left hy)
      refine ⟨o, ?_⟩
      rw [ho', map_add, ho y (hMU hy) b hb, add_zero]
    · obtain ⟨o, ho'⟩ := h1 y (Submodule.mem_sup_right hy)
      refine ⟨o, ?_⟩
      rw [ho', map_add, c_symm0 (ho a ha y (hNU hy)), zero_add]
  · refine sup_le ?_ ?_
    · intro a ha
      obtain ⟨h1, h2⟩ := g_mem_dualIn.1 ha
      refine g_mem_dualIn.2 ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨o, ho'⟩ := h1 m hm
        refine ⟨o, ?_⟩
        rw [ho', map_add, LinearMap.add_apply, c_symm0 (ho a (hM ▸ h2) n (hNU hn)), add_zero]
      · rw [h_span_sup]; exact Submodule.mem_sup_left h2
    · intro b hb
      obtain ⟨h1, h2⟩ := g_mem_dualIn.1 hb
      refine g_mem_dualIn.2 ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨o, ho'⟩ := h1 n hn
        refine ⟨o, ?_⟩
        rw [ho', map_add, LinearMap.add_apply, ho m (hMU hm) b (hN ▸ h2), zero_add]
      · rw [h_span_sup]; exact Submodule.mem_sup_right h2
end Formalism.MainNotions.LatticeGluingRadicals
