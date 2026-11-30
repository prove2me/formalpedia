-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_Q_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:15.628342+00:00
-- url     : https://prove2.me/submissions/27ca6b7d-9c06-43e1-901e-2e5488796cf7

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
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_f8.hex_21.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_radL
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_aniso
import Theorems.hex_b2.hex_08.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_finrank_Q
import Theorems.hex_fe.hex_dd.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_Pr_lat
import Theorems.hex_ad.hex_47.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_radL_le
import Theorems.hex_c9.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_ln_le_Sp
import Theorems.hex_73.hex_eb.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Psi_lat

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
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F')
    (hz'' : IsLift Λ F'') (hG' : Gval F F' ≠ 0) (hPos : PosX F) :
    (k_Q Λ g F F' F'' β).FG ∧
      spanE S (k_Q Λ g F F' F'' β) = k_Sp Λ F F' F'' β ⊓ orth S (k_ln Λ F F' F'' β) ∧
      finrank E ↥(k_Sp Λ F F' F'' β ⊓ orth S (k_ln Λ F F' F'' β)) + finrank E (radL Λ F F' F'' β) =
        finrank E (Hp Λ F F') := by
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have an' := h_Hp_aniso hU' (a_HNd F F' hG') hPos
  obtain ⟨f1, s1⟩ := k_Psi_lat (F'' := F'') (β := β) hΛ hg hz hz' hG' hPos
  obtain ⟨f2, s2⟩ := j_Pr_lat (k_ln_le_Sp (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β))
    (fun x hx => an' x hx.1) f1 s1
  refine ⟨f2, s2, ?_⟩
  have d1 := j_finrank_Q (c_Th_le_Hp (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β)) an'
  have d2 := j_finrank_Q (c_Th_le_radL (F' := F') (β := β) hU'') (fun x hx => an' x (k_radL_le hx))
  have d3 := j_finrank_Q (k_ln_le_Sp (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β))
    (fun x hx => an' x hx.1)
  unfold k_Sp k_ln at *
  omega
end Formalism.MainNotions.LatticeGluingRadicals
