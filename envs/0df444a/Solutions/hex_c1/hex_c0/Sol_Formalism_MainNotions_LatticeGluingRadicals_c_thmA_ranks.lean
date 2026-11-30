-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_thmA_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:58.671082+00:00
-- url     : https://prove2.me/submissions/6eb0ec0a-fb05-4a38-8084-1d8c6794ef41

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
import Theorems.hex_4a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th
import Theorems.hex_ab.hex_36.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th___48b78e38b5e1
import Theorems.hex_f8.hex_21.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_radL
import Theorems.hex_8f.hex_6e.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_radR_7b61a26cac71
import Theorems.hex_21.hex_b4.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_BNondeg_of_rad
import Theorems.hex_6e.hex_eb.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_radL_rank
import Theorems.hex_69.hex_c5.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_rad_eq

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
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') (hN' : HNd F F')
    (hU'' : HU Λ F F'') (hN'' : HNd F F'') (hPos'' : PosX F'') (hT : T ≠ 0) (k : ℕ)
    (hV : finrank E S.V = k + 2 * r + 1) (h1 : finrank E (Hp Λ F F') = k - 1)
    (h2 : finrank E (Hp Λ F F'') = k - 1) (hk : 1 ≤ k) (hnd : ¬ BNondeg Λ F F' F'' β) :
    finrank E (radL Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1 ∧
      finrank E (radR Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1 := by
  have eTh : finrank E (Th'' Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) := by
    rw [c_finrank_Th'' hU' hN', ← c_finrank_Th hU'' hN'']
  have u1 := c_radL_rank hP hU' hU'' hN'' hPos'' hT k hV h2 hk
  have l1 := Submodule.finrank_mono (c_Th_le_radL (F' := F') (β := β) hU'')
  have eq := c_rad_eq (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β)
  rw [h1, h2] at eq
  have hne : finrank E (radL Λ F F' F'' β) ≠ finrank E (Th Λ F F' F'' β) := by
    intro h
    apply hnd
    refine c_BNondeg_of_rad ?_ ?_
    · exact (Submodule.eq_of_le_of_finrank_eq (c_Th_le_radL hU'') h.symm).symm
    · refine (Submodule.eq_of_le_of_finrank_eq (c_Th''_le_radR hP hU') ?_).symm
      omega
  omega
end Formalism.MainNotions.LatticeGluingRadicals
