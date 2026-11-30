-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_comap_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:19.151375+00:00
-- url     : https://prove2.me/submissions/6b1d148b-feb0-41af-ad5c-dfd281e474b8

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
import Theorems.hex_1c.hex_2c.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_iota_inj
import Theorems.hex_b3.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_map_comap
import Theorems.hex_03.hex_a2.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_map
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span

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
theorem _root_.solution {U : Submodule E S.V} {M : Submodule (𝓞 E) S.V} (hM : M.FG) (hs : spanE S M = U) :
    Submodule.IsLattice E (M.comap (g_iota U)) := by
  have hle : M ≤ toO S U := hs ▸ g_le_span M
  refine ⟨?_, ?_⟩
  · apply Submodule.fg_of_fg_map_injective (g_iota U) (g_iota_inj U)
    rw [g_map_comap hle]; exact hM
  · apply Submodule.map_injective_of_injective U.injective_subtype
    rw [← g_span_map, g_map_comap hle, hs, Submodule.map_top, Submodule.range_subtype]
end Formalism.MainNotions.LatticeGluingRadicals
