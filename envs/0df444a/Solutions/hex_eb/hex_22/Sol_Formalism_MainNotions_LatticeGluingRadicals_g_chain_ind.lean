-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_chain_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:41:50.141715+00:00
-- url     : https://prove2.me/submissions/82a5cc01-5b50-4945-ae1d-b5faee422c0c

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
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le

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
open NumberField Module IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (motive : Submodule (𝓞 E) W → Submodule (𝓞 E) W → Prop) (h0 : ∀ A, motive A A)
    (hs : ∀ A B' B : Submodule (𝓞 E) W, A.FG → g_Comm A B → B ≤ B' → B' ≤ A → ∀ P₀ : Ideal (𝓞 E),
      P₀.IsMaximal → ((A ⧸ B'.comap A.subtype) ≃ₗ[𝓞 E] (𝓞 E ⧸ P₀)) → motive B' B → motive A B) :
    ∀ A B : Submodule (𝓞 E) W, A.FG → g_Comm A B → B ≤ A → motive A B := by
  intro A B hA hC hBA
  induction hn : g_idx A B using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have hfin : Module.Finite (𝓞 E) A := Module.Finite.iff_fg.2 hA
    rcases eq_top_or_exists_le_coatom (B.comap A.subtype) with htop | ⟨m, hm, hle⟩
    · have : A = B := le_antisymm (Submodule.comap_subtype_eq_top.1 htop) hBA
      subst this
      exact h0 _
    · have hcm : (m.map A.subtype).comap A.subtype = m :=
        Submodule.comap_map_eq_of_injective A.injective_subtype m
      have hB' : B ≤ m.map A.subtype := fun x hx => ⟨⟨x, hBA hx⟩, hle hx, rfl⟩
      have hB'A : m.map A.subtype ≤ A := Submodule.map_subtype_le A m
      have hsimple : IsSimpleModule (𝓞 E) (A ⧸ (m.map A.subtype).comap A.subtype) := by
        rw [hcm]; exact isSimpleModule_iff_isCoatom.2 hm
      obtain ⟨P₀, hP₀, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hsimple
      refine hs A (m.map A.subtype) B hA hC hB' hB'A P₀ hP₀ e ?_
      have hmul := g_idx_mul hB' hB'A
      have hpos : 0 < g_idx (m.map A.subtype) B :=
        g_idx_pos (g_fg_le hA hB'A) (g_Comm_mono hC hB'A le_rfl)
      have hgt : 1 < g_idx A (m.map A.subtype) := by
        have hf : Finite (A ⧸ (m.map A.subtype).comap A.subtype) := g_fin hA (g_Comm_mono hC le_rfl hB')
        have hnt : Nontrivial (A ⧸ (m.map A.subtype).comap A.subtype) := IsSimpleModule.nontrivial (𝓞 E) _
        exact Finite.one_lt_card
      refine ih (g_idx (m.map A.subtype) B) ?_ _ (g_fg_le hA hB'A) (g_Comm_mono hC hB'A le_rfl) hB' rfl
      rw [← hn, ← hmul]
      exact lt_mul_of_one_lt_right hpos hgt
end Formalism.MainNotions.LatticeGluingRadicals
