-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_inf_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:54.065651+00:00
-- url     : https://prove2.me/submissions/ee0356a5-c5d4-4cd8-be30-39d45b02fe4c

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
import Theorems.hex_bd.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_sat_cancel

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
theorem _root_.solution {U X : Submodule E S.V} (hUX : U ⊓ X = ⊥) {A B : Submodule (𝓞 E) S.V}
    (hA : A ≤ toO S U) (hB : B ≤ toO S U) :
    (A ⊔ toO S X) ⊓ (B ⊔ toO S X) = (A ⊓ B) ⊔ toO S X := by
  apply le_antisymm
  · rintro x ⟨h1, h2⟩
    obtain ⟨a, ha, ξ, hξ, rfl⟩ := Submodule.mem_sup.1 h1
    obtain ⟨b, hb, η, hη, e⟩ := Submodule.mem_sup.1 h2
    have hab : a = b := h_sat_cancel hUX (hA ha) (hB hb) hξ hη e.symm
    exact Submodule.add_mem_sup ⟨ha, hab ▸ hb⟩ hξ
  · exact sup_le (le_inf (le_sup_of_le_left inf_le_left) (le_sup_of_le_left inf_le_right))
      (le_inf le_sup_right le_sup_right)
end Formalism.MainNotions.LatticeGluingRadicals
