-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_del_nested
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:30.148165+00:00
-- url     : https://prove2.me/submissions/db08dd81-229e-4233-96b3-485829923959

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
import Theorems.hex_ec.hex_d1.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_basis
import Theorems.hex_66.hex_4b.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_mul
import Theorems.hex_af.hex_f6.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_eq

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
open NumberField Module
variable {E : Type} [Field E] [NumberField E]
variable {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {A B : Submodule (𝓞 E) (Fin e → E)} (hA : j_Lat A) (hB : j_Lat B) (hBA : B ≤ A) :
    j_del B = ((B.toAddSubgroup.relIndex A.toAddSubgroup : ℕ) : ℚ) * j_del A := by
  obtain ⟨a, ha⟩ := j_exists_basis hA
  obtain ⟨b, hb⟩ := j_exists_basis hB
  rw [j_del_eq ha, j_del_eq hb, j_del_mul hBA ha hb]
end Formalism.MainNotions.LatticeGluingRadicals
