-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___of_sup_8437a9567e57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:11:52.048845+00:00
-- url     : https://prove2.me/submissions/ea4fe691-991d-4c6c-b207-78cac05f4523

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
import Theorems.hex_1f.hex_b4.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_X
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th
import Theorems.hex_1d.hex_63.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_mem_Th___d66cd3e39289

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hU : HU Λ F F'') (hN : HNd F F'') {x : S.V} (h1 : x ∈ Hp Λ F F'')
    (h2 : x ∈ Th Λ F F' F'' β ⊔ Xsp F) : x ∈ Th'' Λ F F' F'' β := by
  obtain ⟨θ, hθ, ξ, hξ, rfl⟩ := Submodule.mem_sup.1 h2
  obtain ⟨θ₂, hh, ha, hb⟩ := c_mem_Th.1 hθ
  have hθ₂ : θ₂ ∈ Th'' Λ F F' F'' β := c_mem_Th''.2 ⟨θ, hh, ha, hb⟩
  have h3 : θ + ξ - θ₂ ∈ Hp Λ F F'' := (Hp Λ F F'').sub_mem h1 hh.2
  have h4 : θ + ξ - θ₂ ∈ Xsp F := by
    have := (Xsp F).add_mem ha hξ
    convert this using 1; abel
  have h5 := c_Hp_X Λ hU hN h3 h4
  rw [sub_eq_zero.1 h5]; exact hθ₂
end Formalism.MainNotions.LatticeGluingRadicals
