-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_genIdx_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:42.670543+00:00
-- url     : https://prove2.me/submissions/3cde90db-4aa1-4a4b-b9c5-532047e1948b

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
import Theorems.hex_3d.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_dualIn_lat
import Theorems.hex_0f.hex_9c.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_map_comap
import Theorems.hex_72.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_comap_lat
import Theorems.hex_d9.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_genIdx_map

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {u : Fin e → S.V} (hu : LinearIndependent E u) {M : Submodule (𝓞 E) S.V} (hM : M.FG)
    (h : spanE S M = Submodule.span E (Set.range u)) (hU : spanE S M ⊓ orth S (spanE S M) = ⊥) :
    j_Lat (M.comap (j_iotaO u)) ∧ j_Lat ((dualIn S M).comap (j_iotaO u)) ∧
    genIdx S (dualIn S M) M =
      (j_del (M.comap (j_iotaO u)) : ℝ) / (j_del ((dualIn S M).comap (j_iotaO u)) : ℝ) := by
  obtain ⟨d1, d2⟩ := j_dualIn_lat hM hU
  have l1 := j_comap_lat hu hM h
  have l2 := j_comap_lat hu d1 (d2.trans h)
  refine ⟨l1, l2, ?_⟩
  rw [← j_genIdx_map hu l2 l1, j_map_comap h, j_map_comap (d2.trans h)]
end Formalism.MainNotions.LatticeGluingRadicals
