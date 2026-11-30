-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.m_UU_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:36.146945+00:00
-- url     : https://prove2.me/submissions/6588267e-3438-446e-b7bc-da00f603967b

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
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (g : ℕ)
variable {Λ F F' g}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hz : IsLift Λ F) (hz' : IsLift Λ F') :
    UU Λ F F' ≤ (Λ ⊓ toO S (Xplus F)) ⊔ (Λ ⊓ toO S (Xplus F')) := by
  have hzX : F.fl.z ∈ Xplus F := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hzX' : F'.fl.z ∈ Xplus F' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  unfold UU
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact le_sup_of_le_left (fun v hv => ⟨hv.1, Submodule.mem_sup_left hv.2⟩)
  · refine le_sup_of_le_left ?_
    rw [Submodule.span_singleton_le_iff_mem, hz.2]
    exact ⟨hz.1, hzX⟩
  · exact le_sup_of_le_right (fun v hv => ⟨hv.1, Submodule.mem_sup_left hv.2⟩)
  · refine le_sup_of_le_right ?_
    rw [Submodule.span_singleton_le_iff_mem, hz'.2]
    exact ⟨hz'.1, hzX'⟩
end Formalism.MainNotions.LatticeGluingRadicals
