-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_pair_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:23.070292+00:00
-- url     : https://prove2.me/submissions/4bda9b8e-2b52-4c9f-a2ee-5c79506f679b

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
import Theorems.hex_08.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mem_lp
import Theorems.hex_f3.hex_f1.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mul_notMem
import Theorems.hex_e1.hex_c0.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_hT_osmul
import Theorems.hex_af.hex_a8.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_hT_osmul_right
import Theorems.hex_ff.hex_f6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_Lam_int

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
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hun : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (P : HeightOneSpectrum (𝓞 E)) {g : ℕ}
    (hg : g ≠ 0) {m u : S.V} (hm : m ∈ d_lp (d_bar P) Λ)
    (hu : u ∈ d_lp P (Ideal.span {(g : 𝓞 E)} • Λ)) : d_PInt P (S.hT m u / g) := by
  have hgE : (g : E) ≠ 0 := Nat.cast_ne_zero.2 hg
  obtain ⟨s, hs, hsm⟩ := d_mem_lp.1 hm
  obtain ⟨t, ht, htu⟩ := d_mem_lp.1 hu
  rw [Submodule.ideal_span_singleton_smul] at htu
  obtain ⟨l₀, hl₀, e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 htu
  obtain ⟨c, hc⟩ := d_Lam_int hun hsm hl₀
  have key : ((d_sO E s : 𝓞 E) : E) * ((t : E) * S.hT m u) = (g : E) * c := by
    rw [← d_hT_osmul_right, ← d_hT_osmul, ← e, d_hT_osmul_right, hc]
    push_cast
    rfl
  refine ⟨d_sO E s * t, d_mul_notMem hs ht, c, ?_⟩
  push_cast
  field_simp
  linear_combination key
end Formalism.MainNotions.LatticeGluingRadicals
