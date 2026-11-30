-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.exists_congruent_unit_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:26:09.856907+00:00
-- url     : https://prove2.me/submissions/c7c5534f-d0fd-454d-9d83-fecb8c5af3ab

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
import Theorems.hex_1c.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_den_fin
import Theorems.hex_32.hex_1d.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_frameAct
import Theorems.hex_06.hex_d6.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_frame_loc
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hg : 0 < g) (hz : IsLift Λ F) (hc : IsFixedConv Λ g F)
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hξ : AdmWit Λ g F F' ξ) :
    ∃ s : 𝓞 E, s - 1 ∈ Ideal.span {(g : 𝓞 E)} ∧
      (∀ b, s • frameDifference F F' ξ b ∈ Ideal.span {(g : 𝓞 E)} • Λ) ∧ (∀ a, s • frame F a ∈ Λ) ∧
      (∀ b, s • frame F' b ∈ Λ) := by
  obtain ⟨s, hs1, hs2⟩ := e_den_fin (W := S.V) g hg
    (ι := Fin (r + 1) ⊕ (Fin (r + 1) ⊕ Fin (r + 1)))
    (Sum.elim (fun _ => Ideal.span {(g : 𝓞 E)} • Λ) (fun _ => Λ))
    (Sum.elim (frameDifference F F' ξ) (Sum.elim (frame F) (frame F'))) (by
      rintro (b | a | b) P hP
      · exact hξ.2.2 b P hP
      · exact e_frame_loc hz hc P hP a
      · have h1 : frameDifference F F' ξ b ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ) :=
          Formalism.HermitianLatticesTheory.locBasic_locS_mono _ Submodule.smul_le_right (hξ.2.2 b P hP)
        have h2 : frameAct (frame F) ξ b ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ) := by
          rw [e_frameAct]
          exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (e_frame_loc hz hc P hP a)
        have h3 : frame F' b = frameDifference F F' ξ b + frameAct (frame F) ξ b := by
          unfold frameDifference; abel
        show frame F' b ∈ _
        rw [h3]
        exact add_mem h1 h2)
  exact ⟨s, hs1, fun b => hs2 (Sum.inl b), fun a => hs2 (Sum.inr (Sum.inl a)),
    fun b => hs2 (Sum.inr (Sum.inr b))⟩
end Formalism.MainNotions.LatticeGluingRadicals
