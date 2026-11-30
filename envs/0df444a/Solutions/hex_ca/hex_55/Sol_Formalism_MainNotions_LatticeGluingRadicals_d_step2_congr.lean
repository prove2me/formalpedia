-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_step2_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:44:42.096638+00:00
-- url     : https://prove2.me/submissions/76e65bf4-559d-437e-a35e-35dfb984b00e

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
import Theorems.hex_63.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_step2
import Theorems.hex_c7.hex_bb.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_locIn_one
import Theorems.hex_5e.hex_ab.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_localCongr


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Tn Tn' : ℕ} {F : LFlag S r (Tn : E)} {F' F'' : LFlag S r (Tn' : E)}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (H' : d_TermHyp Λ g F F') (H'' : d_TermHyp Λ g F F'')
    (hp : IsPair Λ F F' F'' β g) (hA3' : Hp Λ F F' = Th Λ F F' F'' β)
    (hA3'' : Hp Λ F F'' = Th'' Λ F F' F'' β) {a b c d : E}
    (G1 : ∀ y1 ∈ Ylift Λ F F', ∀ y2 ∈ Ylift Λ F F'', ∀ y1' ∈ Ylift' Λ F F',
      ∀ y2'' ∈ Ylift' Λ F F'', y1 - y2 ∈ Xsp F → y2'' - β y1' ∈ Xsp F'' →
      ∀ al al' : E, SgRel F F' y1 y1' al al' →
        SgRel F F'' y2 y2'' (a * al + b * al') (c * al + d * al'))
    (hT : 0 < Tn) (hT' : 0 < Tn') (hcop : Nat.Coprime g (Tn * Tn'))
    (P : Ideal (𝓞 E)) (hP : P.IsPrime) (hTP : (Tn : 𝓞 E) ∈ P ∨ (Tn' : 𝓞 E) ∈ P) :
    Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (a - 1) Tn ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P c Tn ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P b Tn' ∧
      Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (d - 1) Tn' := by
  have hTT : ((Tn * Tn' : ℕ) : 𝓞 E) ∈ P := by
    push_cast
    rcases hTP with h | h
    · exact P.mul_mem_right _ h
    · exact P.mul_mem_left _ h
  have hP0 : P ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hTT
    exact (Nat.mul_pos hT hT').ne' (Nat.cast_eq_zero.1 hTT)
  have hgP : (g : 𝓞 E) ∉ P := by
    intro hg
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have h1 : ((u : ℤ) : 𝓞 E) * (g : 𝓞 E) + ((v : ℤ) : 𝓞 E) * ((Tn * Tn' : ℕ) : 𝓞 E) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) huv
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact P.add_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hTT)
  let Q : HeightOneSpectrum (𝓞 E) := ⟨P, hP, hP0⟩
  refine Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.localCongr E P Tn Tn' a b c d hP hT hT' ?_
  intro u v hu hv
  have := d_step2 H' H'' hp hA3' hA3'' G1 Q hgP u v ((d_locIn_one (P := Q)).1 hu)
    ((d_locIn_one (P := Q)).1 hv)
  exact ⟨(d_locIn_one (P := Q)).2 this.1, (d_locIn_one (P := Q)).2 this.2⟩
end Formalism.MainNotions.LatticeGluingRadicals
