-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_b_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:26.776978+00:00
-- url     : https://prove2.me/submissions/b0651f5f-3a74-4095-b196-1dfdf992f907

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
import Theorems.hex_f8.hex_db.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX
import Theorems.hex_1c.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX__a4a59adea137
import Theorems.hex_72.hex_5f.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_left
import Theorems.hex_52.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_right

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
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) :
    ∀ x' ∈ La Λ g F F', ∀ x'' ∈ La Λ g F F'',
      (x' ∈ Th Λ F F' F'' β ∨ x'' ∈ Th'' Λ F F' F'' β) → bForm β x' x'' = 0 := by
  intro x' hx' x'' hx'' h
  rcases h with h | h
  · exact c_b_vanish_left h (c_La_orthX Λ g hx'') (c_La_orthX' Λ g hx'')
  · exact c_b_vanish_right hP h (c_La_orthX Λ g hx') (c_La_orthX' Λ g hx')
end Formalism.MainNotions.LatticeGluingRadicals
