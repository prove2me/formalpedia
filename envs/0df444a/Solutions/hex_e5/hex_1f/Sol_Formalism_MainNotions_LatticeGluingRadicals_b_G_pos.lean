-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.b_G_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:40:31.318642+00:00
-- url     : https://prove2.me/submissions/65e471c2-33d3-425c-a57b-30e6e3cde751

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
import Theorems.hex_88.hex_df.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_X_X
import Theorems.hex_53.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_tauG
import Theorems.hex_83.hex_2a.Thm_Formalism_MainNotions_LatticeGluingRadicals_base_vector_mem_orth
import Theorems.hex_36.hex_43.Thm_Formalism_MainNotions_LatticeGluingRadicals_base_vector_norm_eq_gram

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
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) {T T' : ℕ} (hT : 0 < T) (F : LFlag S r (T : E))
    (F' : LFlag S r (T' : E)) (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z) (hG : Gval F F' ≠ 0)
    (hP : PosX F) (τ : E →+* ℂ) : 0 < (τ (Gval F F')).re ∧ (τ (Gval F F')).im = 0 := by
  have hT' : (T : E) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  refine ⟨?_, by rw [b_tauG hc]; exact Complex.ofReal_im _⟩
  have hn := base_vector_norm_eq_gram hT F F' hz hz'
  have hX : normalLiftBaseVector F F' ∉ Xsp F := by
    intro h
    rw [b_X_X F h h, mul_zero] at hn
    exact hG hn.symm
  have hp := hP τ _ (base_vector_mem_orth hT' F F') hX
  rw [← hn, map_mul, map_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  exact mul_pos (Nat.cast_pos.2 hT) hp
end Formalism.MainNotions.LatticeGluingRadicals
