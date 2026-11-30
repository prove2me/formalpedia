-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.i_gluing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:06.032299+00:00
-- url     : https://prove2.me/submissions/f38c4936-5edc-4d71-ac44-6bc57e7aeef0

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
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_bd.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_isCompl
import Theorems.hex_59.hex_f5.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_glue
import Theorems.hex_e8.hex_4b.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_glue3
import Theorems.hex_9c.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_det_eq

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (U : Submodule E S.V) (hU : U ⊓ orth S U = ⊥) :
    {m | m ∈ U ∧ ∃ l ∈ Λ, l - m ∈ orth S U} = (dualIn S (Λ ⊓ toO S U) : Set S.V) ∧
    Nonempty
      ((Λ ⧸ ((Λ ⊓ toO S U) ⊔ (Λ ⊓ toO S (orth S U))).comap Λ.subtype) ≃ₗ[𝓞 E]
        (dualIn S (Λ ⊓ toO S U) ⧸ (Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype)) ∧
    Nonempty
      ((dualIn S (Λ ⊓ toO S U) ⧸ (Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype) ≃ₗ[𝓞 E]
        (dualIn S (Λ ⊓ toO S (orth S U)) ⧸
          (Λ ⊓ toO S (orth S U)).comap (dualIn S (Λ ⊓ toO S (orth S U))).subtype)) ∧
    latDet S (Λ ⊓ toO S U) = latDet S (Λ ⊓ toO S (orth S U)) := by
  have hc := i_isCompl U hU
  have ho : ∀ x ∈ U, ∀ y ∈ orth S U, S.hT x y = 0 := fun x hx y hy => (a_mem_orth U y).1 hy x hx
  refine ⟨?_, i_glue Λ hΛ hu hc ho, i_glue3 Λ hΛ hu hc ho, i_det_eq Λ hΛ hu hc ho⟩
  rw [← i_proj_eq Λ hΛ hu hc ho]
  ext m
  exact (i_mem_P Λ).symm
end Formalism.MainNotions.LatticeGluingRadicals
