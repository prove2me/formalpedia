-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_Lat_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:41.657131+00:00
-- url     : https://prove2.me/submissions/7abd79a7-919a-46f0-a101-67d6f64dcf22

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
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_98.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_nat_smul_mem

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
omit [StarRing E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {A B : Submodule (𝓞 E) (Fin e → E)} (hA : j_Lat A) (hB : j_Lat B) : j_Lat (A ⊓ B) := by
  refine ⟨g_fg_le hA.1 inf_le_left, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, hn, hnx⟩ := j_exists_nat_smul_mem A (x := x) (by rw [hA.2]; trivial)
  obtain ⟨m, hm, hmx⟩ := j_exists_nat_smul_mem B (x := x) (by rw [hB.2]; trivial)
  have h1 : (n * m) • x ∈ A ⊓ B := by
    refine ⟨?_, ?_⟩
    · rw [mul_comm, mul_smul]; exact A.toAddSubmonoid.nsmul_mem hnx m
    · rw [mul_smul]; exact B.toAddSubmonoid.nsmul_mem hmx n
  have h0 : ((n * m : ℕ) : E) ≠ 0 := by exact_mod_cast (Nat.mul_pos hn hm).ne'
  have : x = ((n * m : ℕ) : E)⁻¹ • ((n * m) • x) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end Formalism.MainNotions.LatticeGluingRadicals
