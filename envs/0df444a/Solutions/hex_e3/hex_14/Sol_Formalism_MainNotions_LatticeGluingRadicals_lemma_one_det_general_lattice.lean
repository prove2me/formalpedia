-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_one_det_general_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:16:03.162554+00:00
-- url     : https://prove2.me/submissions/7f453155-348f-4cd1-8aa7-cf46b7495fa6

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
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_ca.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_double_span_is_compl_orth
import Theorems.hex_3e.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_disj
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_a3.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_BQ_finite
import Theorems.hex_52.hex_f8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_quotient_embedding
import Theorems.hex_67.hex_d6.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_of_le
import Theorems.hex_e9.hex_6d.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_UU_le_BLat
import Theorems.hex_c9.hex_ab.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_BLat
import Theorems.hex_be.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Thp_le_La
import Theorems.hex_f5.hex_e5.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_La
import Theorems.hex_79.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_orth_nondeg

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
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F')
    (hG : Gval F F' ≠ 0) (hDI : g_DetIndexG S)
    (hglue : latDet S (Λ ⊓ toO S (UUE Λ F F')) = latDet S (Λ ⊓ toO S (orth S (UUE Λ F F')))) :
    latDet S (La Λ g F F') =
      NG Λ F F' / ((Nat.card (BQ Λ F F') : ℝ) * (iIdx Λ g F F' : ℝ)) := by
  have hU : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU' : UUE Λ F F' = U2 F F' := hU
  obtain ⟨hX, hX'⟩ := a_X_le hU
  have hzU : F.fl.z ∈ UUE Λ F F' := by
    rw [hU']; exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hzU' : F'.fl.z ∈ UUE Λ F F' := by
    rw [hU']; exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hfinB : Finite (BQ Λ F F') := m_BQ_finite Λ F F' hΛ
  have hle : Thp Λ F F' ≤ La Λ g F F' := g_Thp_le_La Λ F F' g hX hX' hzU hzU'
  obtain ⟨φ, hφ, -⟩ := lemma_one_quotient_embedding (g := g) hg hz hz' (a_disj (a_HInd F F' hG)) hX hX'
  have hfinQ : Finite (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) :=
    Finite.of_injective φ hφ

  have hThfg : (Thp Λ F F').FG := g_fg_of_le Λ hΛ inf_le_left
  have hLafg : (La Λ g F F').FG := by
    have e : ((Thp Λ F F').comap (La Λ g F F').subtype) ≃ₗ[𝓞 E] Thp Λ F F' :=
      Submodule.comapSubtypeEquivOfLe hle
    have h1 : Module.Finite (𝓞 E) (Thp Λ F F') := Module.Finite.iff_fg.2 hThfg
    have h2 : Module.Finite (𝓞 E) ((Thp Λ F F').comap (La Λ g F F').subtype) :=
      Module.Finite.equiv e.symm
    have h3 : Module.Finite (𝓞 E) (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) :=
      Module.Finite.of_finite
    have h4 : Module.Finite (𝓞 E) (La Λ g F F') :=
      Module.Finite.of_submodule_quotient ((Thp Λ F F').comap (La Λ g F F').subtype)
    exact Module.Finite.iff_fg.1 h4
  have hc : IsCompl (UUE Λ F F') (orth S (UUE Λ F F')) := by rw [hU']; exact double_span_is_compl_orth F F' hG

  have e1 : NG Λ F F' = latDet S (BLat Λ F F') * (Nat.card (BQ Λ F F') : ℝ) := by
    refine hDI (BLat Λ F F') (UU Λ F F') (g_UU_le_BLat Λ F F' hz hz') (g_fg_of_le Λ hΛ inf_le_left) ?_ ?_
    · rw [g_span_BLat Λ F F' hz hz']; rfl
    · rw [g_span_BLat Λ F F' hz hz']; exact hc.inf_eq_bot
  obtain ⟨s1, s2⟩ := g_span_La Λ F F' g hΛ hle
  have e2 : latDet S (Thp Λ F F') = latDet S (La Λ g F F') * (iIdx Λ g F F' : ℝ) := by
    refine hDI (La Λ g F F') (Thp Λ F F') hle hLafg (by rw [s1, s2]) ?_
    rw [s1]; exact g_orth_nondeg _ hc
  have e3 : latDet S (BLat Λ F F') = latDet S (Thp Λ F F') := hglue
  have hB : 0 < (Nat.card (BQ Λ F F') : ℝ) := by exact_mod_cast Nat.card_pos
  have hi : 0 < (iIdx Λ g F F' : ℝ) := by
    have : 0 < Nat.card (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) := Nat.card_pos
    exact_mod_cast this
  rw [e1, e3, e2]
  field_simp
end Formalism.MainNotions.LatticeGluingRadicals
