-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_dual_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:34.354356+00:00
-- url     : https://prove2.me/submissions/1747657e-d99b-4e94-a897-5c97f89babc0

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
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_mono
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_a2.hex_69.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fin
import Theorems.hex_eb.hex_22.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_chain_ind
import Theorems.hex_af.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_eq
import Theorems.hex_f4.hex_15.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dualIn_anti
import Theorems.hex_41.hex_e0.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_step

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hst : g_StarInt E) : ∀ A B : Submodule (𝓞 E) S.V, A.FG → g_Comm A B → B ≤ A →
    g_idx (dualIn S B) (dualIn S A) ≤ g_idx A B := by
  apply g_chain_ind (fun A B => g_idx (dualIn S B) (dualIn S A) ≤ g_idx A B)
  · intro A
    have h1 : ∀ X : Submodule (𝓞 E) S.V, g_idx X X = 1 := by
      intro X
      unfold g_idx
      rw [Submodule.comap_subtype_self]
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    show g_idx (dualIn S A) (dualIn S A) ≤ g_idx A A
    rw [h1, h1]
  · intro A B' B hA hC hBB' hB'A P₀ hP₀ e ih
    have s1 : spanE S A = spanE S B' := g_span_eq (g_Comm_mono hC le_rfl hBB') hB'A
    have s2 : spanE S B' = spanE S B := g_span_eq (g_Comm_mono hC hB'A le_rfl) hBB'
    have hf : Finite (A ⧸ B'.comap A.subtype) := g_fin hA (g_Comm_mono hC le_rfl hBB')
    have hf' : Finite (𝓞 E ⧸ P₀) := Finite.of_equiv _ e.toEquiv
    rw [← g_idx_mul hBB' hB'A, ← g_idx_mul (g_dualIn_anti hB'A s1) (g_dualIn_anti hBB' s2), mul_comm]
    refine Nat.mul_le_mul ih ?_
    have hc : g_idx A B' = Nat.card (𝓞 E ⧸ P₀) := Nat.card_congr e.toEquiv
    rw [hc]
    exact g_dual_step hst s1 hP₀ e
end Formalism.MainNotions.LatticeGluingRadicals
