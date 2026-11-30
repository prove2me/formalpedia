-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.m_gB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:49.629138+00:00
-- url     : https://prove2.me/submissions/262efead-23b5-4b53-a2e7-d9b770f09230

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
import Theorems.hex_49.hex_19.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_gB_card
import Theorems.hex_dd.hex_e1.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_torsionIndex
import Theorems.hex_55.hex_6f.Thm_Formalism_SLP_Final_torsionIndex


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
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T')
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (g : ℕ) (hg : 0 < g) (hfin : Finite (BQ Λ F F')) (K : AddSubgroup (BQ Λ F F'))
    (hK : ∀ x ∈ K, g • x = 0) (hc : (Nat.card K : ℝ) = NE (E := E) g ^ (r + 1)) :
    (Nat.card (gB Λ g F F') : ℝ) ≤ (Nat.card (BQ Λ F F') : ℝ) / NE (E := E) g ^ (r + 1) := by
  have h := Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.torsionIndex (BQ Λ F F') g K hK
  rw [← m_gB_card] at h
  have hpos : 0 < NE (E := E) g ^ (r + 1) := by
    unfold NE; have : (0 : ℝ) < g := by exact_mod_cast hg
    positivity
  rw [le_div_iff₀ hpos, ← hc]
  exact_mod_cast h
end Formalism.MainNotions.LatticeGluingRadicals
